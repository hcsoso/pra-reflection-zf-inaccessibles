# Drawing games for ZF with finitely many inaccessible universes

Fix a natural number $n$. What can we deduce from stopping principles
for the game with $n$ permanent boundaries?

| Assumption added to PRA | Conclusion | Lean entry point |
| --- | --- | --- |
| Primitive recursive stopping | Consistency of $T_n$ and each $\Pi^0_1$ reflection instance | [Finitary.consistency and Finitary.universal](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchComplete.lean) |
| Arithmetic induction on legal histories | Reflection for every arithmetic formula, with number parameters | [Certificate.uniformReflection](TimeTravelZF/UniformReflection.lean) |

The uniform statement concerns **proof production**. For each fixed $n$,
PRA itself proves the correctness of a primitive recursive program that
writes proofs in $U_n=\mathrm{PRA}+\mathrm{TI}_{\mathrm{arith}}(H_n)$.
The induction principle belongs to the proof system checked by the
program's specification. The outer correctness proof uses PRA alone.

## Which set theory and which histories?

Here $T_0$ is ZF. The [axiom checker](TimeTravelZF/SetAxioms.lean) includes
Infinity, Power Set, full Separation and functional Replacement with
parameters. For $n>0$ the [additional sentence](TimeTravelZF/BoundaryUniverse.lean)
requires $W_0\in\cdots\in W_{n-1}$, where each set is transitive,
contains an inductive set and contains the full ambient power set of
each of its elements. If $a\in W_i$ and $f$ is any ambient relation,
one transitive $Q\in W_i$ must collect a witness for each $x\in a$
that has an $f$-witness in $W_i$. The relation itself can lie outside
the universe. The theorem **holds_positive** gives the exact interpretation.

This is the choice-free universe formulation of inaccessibility. The
comparison with a cardinal formulation under Choice and the HOD
interpretation of ZFC are outside this verification. The
[game](TimeTravelZF/InaccessibleGame.lean) is the finite-boundary game
also when $n=0$. No identification with the earlier ZF game's
history tree is assumed. Neither reduction proves that the histories
are well-founded or determines their ordinal ranks.

## What does the generator certify?

Let $e$ encode a signed arithmetic formula and let $m$ be a number of
parameter slots large enough for it. The [reflection instance](TimeTravelZF/BoundaryTheoryReflection.lean)
quantifies over all such tuples and all alleged set-theoretic proofs.
It asserts that a checked proof of the translated numerical instance
implies the arithmetic instance. The [binary law](TimeTravelZF/CertificateUniform.lean)
has the form

$$
\mathrm{PRA}\vdash \forall e\,\forall m\,
\bigl(\mathrm{Form}_m(e)\to
\mathrm{Proof}_{U_n}(F_n(m,e),\mathrm{Refl}_{T_n}(m,e))\bigr).
$$

The same program works with unused parameter slots. For a single input
the [unary law](TimeTravelZF/CertificateGoal.lean) computes the least arity
from $e$, using zero for a sentence. The domain test is exact by
`allCodes`. There is no output requirement for a malformed code.

The [exported theorems](TimeTravelZF/UniformReflection.lean) are in
`TimeTravelZF.Arithmetic.Certificate`.

* `uniformReflection n` gives a primitive recursive program and closed
  PRA deductions of both laws. The witness is introduced as
  `p.binaryProgram` in [selectedResults](TimeTravelZF/CertificateSessionMinimumSeedSelectedReduction.lean).
* `reflectionCertificates n` gives the two numerical PRA proof codes for
  the same program and its unary specialization. `reflectionGenerator n`
  gives the single-input version alone. These are existence theorems.
  No expanded numeral or executable certificate file is distributed.
* [PRAEvidence.checkerIff](TimeTravelZF/CertificateSessionMinimumSeedProposalBookNumeric.lean)
  identifies acceptance of the outer certificate with a closed PRA
  deduction. [Checked.checkerIff](TimeTravelZF/CertificateChecked.lean)
  identifies acceptance of an output with a closed deduction in $U_n$.
  [Target.statementEq](TimeTravelZF/CertificateTarget.lean) identifies
  its conclusion for every permitted parameter count.

* [reflectionAtCount and reflectionOutput](TimeTravelZF/ReflectionConsequences.lean)
  specialize the PRA law to a prescribed number of slots and identify
  the generated numbers as codes of actual history-induction deductions.
  Taking one slot also covers a formula in which the parameter never occurs.

## How the controller closes the proof

The comparison rule needs representations at both comparison sites.
In the variable case only one representation is initially available.
Two [variable derivations](TimeTravelZF/CertificateSessionMinimumSeedProposalBookTermsVariable.lean)
supply the missing directions. They occupy positions 13 and 14 of the
[transfer catalogue](TimeTravelZF/BoundaryTITransferTraces.lean), counted from zero.
The [controller reduction](TimeTravelZF/CertificateSessionMinimumSeedProposalBookClosure.lean)
uses the two entry equalities and proves the width bounds for the
atomic and quantified cases. The final theorem discharges both
equalities by computation.

## Finitary reduction for each boundary count

The [combined proof](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchComplete.lean)
exports the following results in `TimeTravelZF.Inaccessible.Finitary`.
For each fixed natural number `n`, including zero, `legalPlays n` is a
closed PRA deduction quantified over the proof code and play length.
The budget is one plus the output of `budgetPred n`. The schedule is
`strategy n`. The proof uses the manuscript game and the project's
`Theory.refute n` checker.

`sound n` derives consistency in PRA from the single stopping instance
for that schedule. `consistency n` applies the stopping scheme.
`universalInPRA` and `universal` give the corresponding deductions for
each universally quantified bounded matrix with number parameters.

## Reproducing the checks

```sh
git clone --recurse-submodules https://github.com/hcsoso/time-travel-zf-lean.git
cd time-travel-zf-lean
lake build
lake env lean Audit.lean
lake env lean AuditAll.lean
```

Lean 4.36.0 is pinned. For an existing checkout, run
`git submodule update --init` first. The aggregate module is `TimeTravelZF.lean`.
`Audit.lean` lists the trust dependencies of selected results. `AuditAll.lean`
checks every declaration loaded from the project and `Dots.Graph`, including
private and generated ones. It fails on dependencies outside `propext`,
`Quot.sound` and `Classical.choice`. An axiom audit does not discharge the
explicit hypotheses of the theorems.

## Reuse and limits

The dependency [wxkj99/PTO-ZF](https://github.com/wxkj99/PTO-ZF/tree/c9407281940570d07d9691de4b83eb303123ec5e)
is pinned as a Git submodule. This build uses its `Dots.Graph` directly.
[GraphFacts](TimeTravelZF/GraphFacts.lean) proves the needed closure properties.
Upstream `Dots.zf_pto_dots` concerns a different game and a Lean ordinal equality.
Its seed is empty, its writes are homogeneous, and its fold uses three credit
bounds. [Budget](TimeTravelZF/Budget.lean) checks the numerical part of a
possible comparison with initial control 3N+2. The direct replay uses no
transfer of termination from that game.

[Development notes](DEVELOPMENT.md) preserve the earlier proof stages,
including interim gaps and alternative approaches.
