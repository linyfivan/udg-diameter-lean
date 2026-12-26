# Why the theorem holds: a plain-language overview

This is a simplified picture of the algorithm and of what the Lean proof establishes. It leaves out
constants and many details. The Lean files are the authority; this text only explains what they do.

## 1. The problem and the obvious solution

You are given n points in the plane. Connect two points when their distance is at most 2, which is the
same as saying that the radius-1 disks around them touch. The diameter is the largest number of steps
needed to go from one point to another along these edges.

The obvious method runs a breadth-first search (BFS) from every point. With a grid of cells, one BFS on a
unit-disk graph takes about n steps, so all of them together take about **n²** steps. The goal is to be
substantially faster than n².

## 2. The key observation: few distance patterns

Balls in a unit-disk graph ("all points within r steps of v") have a restricted structure; technically,
they have bounded VC-dimension. In plain terms, n points produce far fewer than 2ⁿ patterns of "who is
near whom": only polynomially many. Many BFS results therefore repeat each other. If points with the
same pattern are grouped, each group needs to be handled only once.

## 3. The main structure

Choose a parameter Δ = n^{1/8}.

1. **Cut the graph into pieces.** A random procedure splits the graph into pieces whose points are
   within Δ steps of the piece's representative. Points on the borders between pieces are called
   boundary points; there are about n/Δ of them.
2. **BFS from every boundary point.** That is n/Δ searches of about n steps each: about **n²/Δ**.
3. **Eccentricities from boundary distances.** A shortest path from a point s inside a piece to a point t
   outside it must cross a boundary point b of the piece:

       d(s, t) = min over boundary points b of ( d(s, b) + d(b, t) ).

   For each outside point t, record the offsets d(b, t) − d(representative, t) over the boundary points
   b. This is the pattern of t; every offset lies between −2Δ and 2Δ. By the observation in Section 2
   there are few distinct patterns, far fewer than n. Points with the same pattern behave identically
   for every s in the piece, so it is enough to keep the farthest point of each pattern.

## 4. Two kinds of pieces

- **Small pieces** (few boundary points): list all patterns and evaluate them directly. Cost about
  n·Δ⁷.
- **Large pieces** (many boundary points): grow the balls one radius at a time. The ball of radius r
  around s is the union of the radius-(r−1) balls of its neighbours. Balls are stored as lists of
  intervals in a well-chosen order of the points (sorted by distances to a random sample), and the same
  pattern-counting argument keeps the number of intervals small. Each of the technical steps here is arranged
  to cost about n·Δ⁷ + n²/Δ.

## 5. Why 15/8

The costs have two shapes:

- n²/Δ, which gets cheaper as Δ grows (fewer boundary points);
- n·Δ⁷, which gets more expensive as Δ grows (more patterns and intervals).

They balance when n²/Δ = n·Δ⁷, that is Δ = n^{1/8}, and the total is n² / n^{1/8} = **n^{15/8}**. The
"+ε" in the theorem absorbs logarithmic factors and other small losses.

The overall framework (pieces, boundary distances, patterns, interval lists) follows Chan et al.
(arXiv:2510.16346). In this program every cost term is brought down to n·Δ⁷ or n²/Δ; one ingredient is a
cache of the union computations on dense cells that is reused across rounds instead of recomputed.

## 6. Why the answer is always exact

Randomness is used only to cut the graph and to sample the order of points. It changes how long the
program runs, never what it computes: every step evaluates exact distance identities. So whenever the
program stops, its answer is the exact diameter, whatever the random bits were. (Such an algorithm is
called Las Vegas.)

- **Disconnected graphs:** the program returns ∞, which is the diameter of a disconnected graph.
- **Coincident, collinear or cocircular points:** the theorem covers every list of real coordinates,
  so no general-position assumption is needed.

## 7. What Lean actually checks

The explanation above is intuition. The Lean development proves something more concrete:

- **A real program.** The algorithm is written as an actual real-RAM machine program. Lean proves that on every input
  and every random tape it never faults and that, when it stops, the answer is the exact diameter.
- **Its running time.** The cost of every instruction is added up, and Lean proves that the expected
  number of steps is at most C·n^{15/8+ε}. The balance of Section 5 appears as a term-by-term ledger in
  `BeyondImp038LedgerAudit.lean`.
- **Its use of real numbers.** Separate theorems certify that all real arithmetic happens in eight
  fixed subroutines and that every stored real number is a depth-19 expression over the input, fixed
  constants and word-size integers. These certificates are meant to exclude the "integer packing" trick that
  the cost model would otherwise allow, within the limits stated in the README.

All of this depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); see
`scripts/PrintAxioms.lean`.
