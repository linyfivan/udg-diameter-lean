# Exact diameter of unit-disk graphs in Lean 4

This repository is a practice project in **AI-agent-assisted theorem proving**. AI agents wrote and
proved everything here in Lean 4, under the direction of a user who does not have a professional
mathematics background. **No human mathematician has reviewed the mathematics.** Lean's kernel checks
every proof, but read the statements yourself before you rely on them.

## What is proved

There is one fixed program in an exact real-RAM model that, for every finite list of points in the plane:

- never crashes, and whenever it stops it returns the **exact diameter** of the unit-disk graph
  (two points are adjacent when their distance is at most 2; the diameter is ∞ if the graph is
  disconnected and 0 when there is at most one point);
- stops with probability 1;
- runs in **expected time O(n^{15/8+ε})** for every ε > 0, uniformly over all inputs.

Coordinates can be any real numbers. Points may coincide, and nothing assumes general position.

The same program also comes with two certificates about how it uses real numbers:

- **Confined real arithmetic.** All real arithmetic happens inside eight fixed subroutines, and each one
  is called within its contract.
- **Bounded real-value provenance.** Every real number the program ever stores can be written as an
  expression of depth at most 19 over the input coordinates, a few fixed constants and word-size integers.

This matters because the model charges one step for `floor` and arithmetic on real numbers of any size,
which in principle allows "integer packing" (encoding many numbers into one real and computing with them
all at once). The two certificates are meant to exclude that trick. They do not bound bit complexity, and
they do not forbid every fixed-size encoding (the integers allowed in the expressions have about
96·log₂ n bits).

The algorithm builds on the framework of Chan, Chang, Gao, Kisfaludi-Bak, Le and Zheng
(arXiv:2510.16346). [`docs/PROOF-OVERVIEW.md`](docs/PROOF-OVERVIEW.md) explains in plain language why the
bound holds.

## What it does not say

- Nothing about bit complexity, floating-point behaviour or practical speed. The bound is asymptotic: the
  fast path is used only for n > 2136⁸ ≈ 4.3 × 10²⁶, and smaller inputs use exact all-pairs BFS.
- The running time is an **expected** bound: for every input, the expectation is taken over the
  program's random bits.

## The theorems

| Lean name | Says |
|---|---|
| `UDG.Improvement.ExactDiameterLasVegas15_8` (`ImprovedTarget15.lean`) | the statement above (correctness, termination, expected time) |
| `BeyondImp038Target.exactDiameterLasVegas15_8_named` | proof of that statement |
| `BeyondImp038NPCert.final15_8_np` | same program: statement plus confined real arithmetic |
| `UDG.Ram.BaseNPEndpoint.final15_8_with_baseNP` | same program: statement, confined real arithmetic and depth-19 provenance |

Start reading the definitions in `BaselineSpec.lean` (graph and diameter), `RealRamPrimitives.lean` and
`RealRam.lean` (machine model), and `BaselineTarget.lean` (randomness and expected running time).

## Build and check

You need [elan](https://github.com/leanprover/elan) (Lean 4.35.0 and a pinned Mathlib are selected
automatically).

```sh
lake exe cache get      # download prebuilt Mathlib
lake build              # build the final targets
lake lean scripts/PrintAxioms.lean
```

The last command should report only the standard axioms `propext`, `Classical.choice` and
`Quot.sound` for each theorem. There is no `sorry`, `native_decide` or custom axiom.

## Project statistics

| | |
|---|---|
| Development time | 30 days (2026-11-27 to 2026-12-26) |
| Human prompts | 929 |
| Agent sessions | 10 |
| Sub-agent runs | 517 |
| AI output tokens | 54.4 million |

## Licence

Apache-2.0 (see `LICENSE`).
