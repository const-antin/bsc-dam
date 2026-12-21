{-# LANGUAGE BangPatterns #-}
-- |The GraphPaths module provides an efficient mechanism for
-- recording the set of paths between nodes in a directed graph.
-- The GraphPaths routines operate in the IO monad because they
-- use unboxed IO arrays internally for efficiency.
module GraphPaths ( -- *Types
                    GraphPathInfo
                    -- *Functions
                  , computeGraphPaths
                  , hasPath
                  , addPath
                  , isAcyclic
                  ) where

import Control.Monad (when, unless, forM_)

import Data.Array ((!))
import Data.Array.Base (unsafeRead, unsafeWrite)
import Data.Array.IO
import qualified Data.Graph as G
import qualified Data.Tree as T
import qualified Data.Map as M
import qualified Data.Set as S
import Data.Word
import Data.Bits

-- import Debug.Trace(traceM)

-- |A packed bit matrix (64-bit words for fast transitive closure)
data BitMatrix =
    BitMatrix { rows :: !Int
              , cols :: !Int
              , words_per_row :: !Int
              , arr :: !(IOUArray Int Word64)
              }

-- |Find the word index and bit within the word corresponding
-- |to the [r,c] bit of the matrix
convIdx :: BitMatrix -> Int -> Int -> (Int, Int)
convIdx mat r c =
    let !start_of_row = r * words_per_row mat
        !word_idx = c `shiftR` 6
        !offset = c .&. 63
    in (start_of_row + word_idx, offset)
{-# INLINE convIdx #-}

-- |Internal helper function to extract the [r,c] bit from a matrix
isBitSet :: BitMatrix -> Int -> Int -> IO Bool
isBitSet mat r c =
    do let (!word_idx, !offset) = convIdx mat r c
       word <- unsafeRead (arr mat) word_idx
       return $! testBit word offset
{-# INLINE isBitSet #-}

-- |OR row starting at dstRowStart into row starting at targetRowStart
orRowInto :: IOUArray Int Word64 -> Int -> Int -> Int -> IO ()
orRowInto the_arr !targetRowStart !dstRowStart !wpr = go 0
  where
    go !n
      | n >= wpr  = return ()
      | otherwise = do
          w2 <- unsafeRead the_arr (dstRowStart + n)
          when (w2 /= 0) $ do
              w1 <- unsafeRead the_arr (targetRowStart + n)
              let !w' = w1 .|. w2
              when (w' /= w1) $
                  unsafeWrite the_arr (targetRowStart + n) w'
          go (n + 1)
{-# INLINE orRowInto #-}

-- |Internal helper function to update the matrix with new paths
updatePaths :: BitMatrix -> Int -> Int -> IO ()
updatePaths mat !src !dst =
    do let !wpr = words_per_row mat
           !numRows = rows mat
           !start_of_dst_row = dst * wpr
           !dst_word_idx = dst `shiftR` 6
           !dst_bit_offset = dst .&. 63
           !src_word_idx = src `shiftR` 6
           !src_bit_offset = src .&. 63
           the_arr = arr mat
           update_row :: Bool -> Int -> IO ()
           update_row !force !r = do
               let !start_of_row = r * wpr
               ok <- if force
                     then return True
                     else do
                         w0 <- unsafeRead the_arr (start_of_row + src_word_idx)
                         return $! testBit w0 src_bit_offset
               when ok $ do
                   w <- unsafeRead the_arr (start_of_row + dst_word_idx)
                   unless (testBit w dst_bit_offset) $ do
                       unsafeWrite the_arr (start_of_row + dst_word_idx) (setBit w dst_bit_offset)
                       orRowInto the_arr start_of_row start_of_dst_row wpr
           loopRows !r
             | r >= numRows = return ()
             | r == src     = loopRows (r + 1)
             | otherwise    = update_row False r >> loopRows (r + 1)
       update_row True src
       loopRows 0

-- |The GraphPathInfo records a map from node values to matrix
-- indices, along with a matrix of paths between nodes.  If node "A"
-- maps to index_A and node "B" maps to index_B, then if the
-- bit[indexA,indexB] is set in the matrix it indicates there is a
-- directed path from node "A" to node "B" in the graph.
data GraphPathInfo a =
    GraphPathInfo { -- |map from nodes to matrix indices
                    node_idx_map :: M.Map a Int
                    -- |packed boolean matrix of directed paths
                  , path_matrix  :: BitMatrix
                  }

-- |Given a directed graph in a map-of-sets representation, computes
-- all of the directed paths and returns a GraphPathInfo.
-- For DAGs (the common case), computes the full transitive closure in a single
-- reverse-topological pass O((V + E) * V/64) instead of O(E * V^2/32).
computeGraphPaths :: (Ord a) =>
                     M.Map a (S.Set a)    -- ^input graph (as a map-of-sets)
                  -> IO (GraphPathInfo a) -- ^resulting path graph summary
computeGraphPaths g =
    do let idx_map = M.fromList (zip (M.keys g) [0::Int ..])
           !num_nodes = M.size idx_map
           !num_words = (num_nodes + 63) `shiftR` 6
           !arr_bound = if num_nodes == 0 then 0 else num_nodes * num_words - 1
       the_arr <- newArray (0, arr_bound) 0
       let edge_list = [ (i1, i2)
                       | (v, wset) <- M.toList g
                       , let i1 = idx_map M.! v
                       , w <- S.toList wset
                       , let i2 = idx_map M.! w
                       ]
           mat = BitMatrix { rows = num_nodes
                           , cols = num_nodes
                           , words_per_row = num_words
                           , arr = the_arr
                           }
       when (num_nodes > 0) $ do
           let adj = G.buildG (0, num_nodes - 1) edge_list
               sccs = map T.flatten (G.scc adj)
               isDag = all (\c -> case c of
                                    [u] -> u `notElem` (adj ! u)
                                    _   -> False) sccs
           if isDag
             then
               -- Data.Graph.scc returns sinks first (reverse topological order)
               forM_ sccs $ \comp -> case comp of
                 [u] -> do
                     let !uRow = u * num_words
                     forM_ (adj ! u) $ \v -> do
                         let !vWordIdx = uRow + (v `shiftR` 6)
                             !vBitOff  = v .&. 63
                         w <- unsafeRead the_arr vWordIdx
                         unsafeWrite the_arr vWordIdx (setBit w vBitOff)
                         orRowInto the_arr uRow (v * num_words) num_words
                 _ -> return ()
             else
               mapM_ (uncurry (updatePaths mat)) edge_list
       return $ GraphPathInfo idx_map mat

-- |Test if a directed path exists from a source node to a destination node
hasPath :: (Ord a) =>
           GraphPathInfo a -- ^the graph path summary to use for path testing
        -> a               -- ^the source node
        -> a               -- ^the destination node
        -> IO Bool         -- ^result is True when a directed path exists from source to destination
hasPath g src dst =
    isBitSet (path_matrix g) (node_idx_map g M.! src) (node_idx_map g M.! dst)

-- |Update the graph path summary information with the existence of a
-- new path, including all paths implied by the combinations of the
-- new path with existing paths.
addPath :: (Ord a) =>
           GraphPathInfo a -- ^original graph path summary
        -> a               -- ^the source node
        -> a               -- ^the destination node
        -> IO ()
addPath g src dst =
    updatePaths (path_matrix g) (node_idx_map g M.! src) (node_idx_map g M.! dst)

-- |Test for the absence of any cyclic paths in the graph
isAcyclic :: GraphPathInfo a -- ^graph path summary
          -> IO Bool         -- ^result is True when there are no cyclic paths in the graph
isAcyclic g =
    do let !num_nodes = M.size (node_idx_map g)
           go !idx
             | idx >= num_nodes = return True
             | otherwise = do
                 cyc <- isBitSet (path_matrix g) idx idx
                 if cyc then return False else go (idx + 1)
       go 0
