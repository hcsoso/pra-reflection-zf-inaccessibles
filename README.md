# Draw and Time-Travel for ZF

This is a Lean 4 formalization in progress of Theorem 1.1 of *From draw and
time-travel to arithmetic reflection for ZF*. The full theorem remains open here.

The first reduction uses a single primitive recursive schedule with a proof-code
parameter. Its stopping instance should yield consistency and Π⁰₁ reflection over
PRA. The second reduction uses arithmetic maximality on legal histories. For this
extension U the final target is a primitive recursive function f together with a
PRA proof that f(e) is a U-proof of the corresponding reflection sentence for
every arithmetic formula code e.

## Reproducing the checks

```sh
git clone --recurse-submodules https://github.com/hcsoso/time-travel-zf-lean.git
cd time-travel-zf-lean
lake build
lake env lean Audit.lean
```

Lean 4.36.0 is pinned. For an existing checkout, run
`git submodule update --init` first. The aggregate module is `TimeTravelZF.lean`.
`Audit.lean` lists the trust dependencies of selected results.

## What has been checked

* [Game](TimeTravelZF/Game.lean) implements the paper's game. A trip records its
  pivot witness. The two summands on a trip are numbered consecutively, past
  first. [Archive](TimeTravelZF/Archive.lean) proves that histories of every
  successful replay refer to the correct saved pages and point equality
  preserves birth ticks.
* [ConcreteReturn](TimeTravelZF/ConcreteReturn.lean) proves the two gluings for
  a membership certificate and Collection on the board.
  [DrawReturn](TimeTravelZF/DrawReturn.lean) treats an intervening legal suffix.
  [Minimum](TimeTravelZF/Minimum.lean) checks the adjacent pairs used for a
  minimum search.
* [Induction](TimeTravelZF/Induction.lean) constructs legal histories at budget
  m+1 and derives ordinary induction from maximality on families of failures.
* [Signed](TimeTravelZF/Signed.lean) generates the numerical clauses of §8 and
  verifies them at each subformula occurrence. [Applications](TimeTravelZF/Applications.lean)
  uses the signed interpretation and a projected family of histories. The
  deterministic and arithmetic arguments both require local progress.
* [Arithmetic](TimeTravelZF/Arithmetic.lean) adapts the general PR programs and
  first-order proof rules from the arithmetic kernel of
  [finite-order-bms-lean](https://github.com/hcsoso/finite-order-bms-lean/tree/85d2b21de503149917622eb8feb897254644207e/FiniteOrderBMS).
  [Stopping](TimeTravelZF/Stopping.lean) constructs object-level proofs of
  uniform finite prefixes and the ensuing consistency implication, conditional
  on PRA derivations of the initial and successor invariants.
* [SetCodes](TimeTravelZF/SetCodes.lean) connects numerical ZF proof codes to
  [proof scripts](TimeTravelZF/SetProof.lean) with the fixed axioms, Separation
  and functional Replacement. [TranslationCheck](TimeTravelZF/TranslationCheck.lean)
  checks the arithmetic translation semantically under its hypotheses on omega.
* [ArityProgram](TimeTravelZF/ArityProgram.lean) verifies a primitive recursive
  program for arithmetic formula recognition on every numerical input.
  [ProperProgram](TimeTravelZF/ProperProgram.lean) checks strict extension on
  encoded histories. [EvaluationProof](TimeTravelZF/EvaluationProof.lean)
  constructs a PRA derivation of a fixed program's value on numerals.
* [Schemes](TimeTravelZF/Schemes.lean) specifies the two termination principles.
  [Reflection](TimeTravelZF/Reflection.lean) derives the final object deduction
  from local proof obligations and gives its meaning under representation
  hypotheses. [PiOne](TimeTravelZF/PiOne.lean) uses a separate hypothesis
  producing a proof of contradiction from a bounded counterexample.

## Reuse and limits

The dependency [wxkj99/PTO-ZF](https://github.com/wxkj99/PTO-ZF/tree/c9407281940570d07d9691de4b83eb303123ec5e)
is pinned as a Git submodule. This build uses its `Dots.Graph` directly.
[GraphFacts](TimeTravelZF/GraphFacts.lean) proves the needed closure properties.
Upstream `Dots.zf_pto_dots` concerns a different game and a Lean ordinal equality.
Its seed is empty, its writes are homogeneous, and its fold uses three credit
bounds. [Budget](TimeTravelZF/Budget.lean) checks the numerical part of a
possible comparison with initial control 3N+2. The direct replay uses no
transfer of termination from that game.

The outstanding work includes the interpretation of ZF in the auxiliary
calculus, the compiled strategy and its PRA progress derivations, primitive
recursive programs for legal replay, proof checking and translation, and the
bounded counterexample deductions. The full reflection target also needs a
code for U-proofs and a uniform proof in PRA that the generator succeeds.
The fixed-program evaluation procedure alone does not give this uniform proof.
