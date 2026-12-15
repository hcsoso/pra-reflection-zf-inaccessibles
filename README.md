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
* [Return](TimeTravelZF/Return.lean) checks the geometry of return, opening a
  membership certificate and Collection under explicit board invariants.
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
* [SetSyntax](TimeTravelZF/SetSyntax.lean) implements the relational language
  of ZF and checks variable binding and substitution.

## Reuse and limits

The dependency [wxkj99/PTO-ZF](https://github.com/wxkj99/PTO-ZF/tree/c9407281940570d07d9691de4b83eb303123ec5e)
is pinned as a Git submodule. This build uses its `Dots.Graph` directly.
[GraphFacts](TimeTravelZF/GraphFacts.lean) proves the needed closure properties.
Upstream `Dots.zf_pto_dots` concerns a different game and a Lean ordinal equality.
Its seed is empty, its writes are homogeneous, and its fold uses three credit
bounds. [Budget](TimeTravelZF/Budget.lean) checks the numerical part of a
possible comparison with initial control 3N+2. The direct replay uses no
transfer of termination from that game.

The outstanding work includes the concrete ZF interpretation, the compiled
checker and its progress derivations, the arithmetization of replay and proof
checking, bounded counterexample deductions, and the uniform syntactic check
in PRA of the full reflection proof generator. The semantic implications in
Lean leave these obligations open.
