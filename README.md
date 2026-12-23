# Drawing games and arithmetic reflection for ZF

## A step in Gentzen’s program

Suppose a proof uses the power set axiom, or even inaccessible universes,
to settle a question about natural numbers. How much of that set theory
must we accept to trust the arithmetic conclusion?

Gentzen’s consistency proof for arithmetic separated a finitary analysis
of proofs from a principle of descent up to $\varepsilon_0$, the least ordinal fixed by exponentiation with base $\omega$, the first infinite ordinal. This project
pursues the same question for set theory. Here the objects of descent are
finite histories of a game played with dots, arrows and saved boards.

**The reduction itself is proved in primitive recursive arithmetic (PRA).**
For full arithmetic reflection, PRA proves that a single primitive recursive
program produces valid proofs of every reflection instance. Those proofs
use arithmetic induction on the game histories. This distinction tells us
exactly where the additional trust enters.

The long-term aim is to understand how much trust in Zermelo–Fraenkel set theory with Choice (ZFC) can be replaced
by finitary reasoning and a combinatorial well-foundedness principle.
The verified results cover ZF and its extensions by any fixed finite
number of inaccessible universes in a choice-free formulation. The
transfer to ZFC remains outside this verification.

## Which game histories do we use?

Fix a nonnegative integer $n$. Write $T_n$ for Zermelo–Fraenkel set
theory (ZF) with a chain of $n$ inaccessible universes, defined below.
In particular, $T_0$ is ZF. The [drawing game](TimeTravelZF/InaccessibleGame.lean)
has $n$ permanent boundaries. Choose a positive integer $N$ as the
initial budget. A move may draw new dots, descend to a dot or return
to an earlier board.

A **history** is a finite list of moves. It is legal if we can start
from the initial board for $n$ and $N$ and carry out every move in
order. Write

$$
H_{n,N}=\{h\mid h\text{ is a legal history for }n\text{ and }N\},
\qquad H_n=(H_{n,N})_{N\ge 1}.
$$

Each $H_{n,N}$ is a tree rooted at the empty history. Its children
are obtained by appending one legal move. A **proper extension** adds
one or more moves. Even a return to an earlier board lengthens the
history. Well-foundedness here means that no tree in the family has
an infinite branch.

## What does the game have to do with consistency?

Given a purported proof of contradiction in $T_n$, a primitive recursive
procedure computes a budget and proposes successive moves. **PRA proves
that if the proof is valid, every finite prefix of this play is legal.**

The [stopping scheme](TimeTravelZF/InaccessibleStopping.lean)
$\mathrm{Stop}_{\mathrm{pr}}(H_n)$ has one assertion for each primitive
recursive function $f$ of three natural numbers. For every budget
$N\ge 1$ and input $a$, the proposed move codes $f(N,a,i)$ at steps
$i=0,1,2,\ldots$ must eventually yield an illegal prefix.

Write $\vdash$ for formal derivability and $\mathrm{Con}(T_n)$ for the
assertion that no natural number codes a $T_n$-proof of contradiction.
The [finitary reduction](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchComplete.lean)
gives

$$
\mathrm{PRA}+\mathrm{Stop}_{\mathrm{pr}}(H_n)
\vdash \mathrm{Con}(T_n).
$$

PRA proves the implication from just the stopping instance for the
constructed schedule. That same instance gives $\Pi^0_1$ reflection,
meaning that every theorem of $T_n$ consisting of universal number
quantifiers followed by a bounded arithmetic formula holds for the
indicated numbers. A counterexample would give a finite calculation
refuting the theorem and hence a contradiction.

## What does full reflection add?

Consider the claim that a program halts on every input. For each input
there must exist a halting time. If the program runs forever on one
input, no finite stretch of that run alone establishes the failure.

For arbitrary arithmetic formulas we use
$\mathrm{TI}_{\mathrm{arith}}(H_n)$, the [scheme of arithmetic induction
on histories](TimeTravelZF/InaccessibleInduction.lean). For each budget
and each arithmetic property of histories, with number parameters
allowed, the scheme says that if some legal history has the property,
then one has it with no proper legal extension having it. Applied to
counterexamples, this gives induction from longer histories to shorter ones.

Let $\varphi(\vec x)$ be an arithmetic formula with a finite tuple of
number variables $\vec x$. Write $\mathrm{Prov}_{T_n,\varphi}(\vec x)$
for the arithmetic assertion that there exists a $T_n$-proof of the
set-theoretic translation of $\varphi$ with the given numbers substituted
as numerals. Define its [reflection sentence](TimeTravelZF/BoundaryTheoryReflection.lean) by 

$$
\mathrm{Refl}_{T_n}(\varphi)=
\forall\vec x\,
\bigl(\mathrm{Prov}_{T_n,\varphi}(\vec x)\to\varphi(\vec x)\bigr).
$$

For every such formula the construction gives

$$
\mathrm{PRA}+\mathrm{TI}_{\mathrm{arith}}(H_n)
\vdash \mathrm{Refl}_{T_n}(\varphi).
$$

For a sentence, a concrete $T_n$-proof supplies the premise by finite
verification. Applying reflection gives the sentence in
$\mathrm{PRA}+\mathrm{TI}_{\mathrm{arith}}(H_n)$.

## Exactly what is proved in PRA?

We can express the entire proof construction as a statement about numbers.

* $\mathrm{Form}_{\mathrm{arith}}(e)$ says that the natural number $e$
  codes a well-formed arithmetic formula.
* For such a code $e$, $R_n(e)$ computes the code of the reflection
  sentence for that formula, using its least required number of parameter slots.
* $\mathrm{Proof}_{S}(p,r)$ says that $p$ codes a deduction in the
  indicated system $S$ of the sentence with code $r$.

For each fixed $n$ there is a primitive recursive function $F_n$ that
takes a formula code and returns a proof code. **PRA alone proves the
following uniform correctness statement.**

$$
\mathrm{PRA}\vdash
\forall e\,\bigl(\mathrm{Form}_{\mathrm{arith}}(e)
\to \mathrm{Proof}_{\mathrm{PRA}+\mathrm{TI}_{\mathrm{arith}}(H_n)}
(F_n(e),R_n(e))\bigr).
$$

PRA checks that each use of history induction has the prescribed
syntactic form. This explains how one finitary proof can cover every
arithmetic formula. To accept the conclusions of the generated proofs,
we still need to justify arithmetic induction on the game histories.

## Where to find the proofs

Lean verifies both the [object-level PRA deductions](TimeTravelZF/UniformReflection.lean)
and the [meaning of the proof checker](TimeTravelZF/CertificateSessionMinimumSeedProposalBookNumeric.lean).
The unary generator reads the least parameter count from the formula.
A binary version also accepts extra unused parameter slots.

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
  identifies acceptance of an output with a closed deduction in $\mathrm{PRA}+\mathrm{TI}_{\mathrm{arith}}(H_n)$.
  [Target.statementEq](TimeTravelZF/CertificateTarget.lean) identifies
  its conclusion for every permitted parameter count.
* [reflectionAtCount and reflectionOutput](TimeTravelZF/ReflectionConsequences.lean)
  specialize the PRA law to a prescribed number of slots and identify
  the generated numbers as codes of actual history-induction deductions.
  Taking one slot also covers a formula in which the parameter never occurs.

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
comparison with a cardinal formulation under Choice and the interpretation of ZFC via hereditarily ordinal-definable sets are outside this verification. The
[game](TimeTravelZF/InaccessibleGame.lean) is the finite-boundary game
also when $n=0$. No identification with the earlier ZF game's
history tree is assumed. Neither reduction proves that the histories
are well-founded or determines their ordinal ranks.

## How do these definitions compare with other Lean libraries?

The reduction depends on three choices. What counts as reflection?
Which induction rules may the outer proof use? Which set-theoretic
deductions does the proof checker recognize?

### Uniform reflection

FormalizedFormalLogic’s [uniform reflection schema](https://github.com/FormalizedFormalLogic/Foundation/blob/9167f2d0e383d5ab6bd2ff4af6d00a4eca893de5/Foundation/FirstOrder/Incompleteness/Reflection/Uniform.lean)
applies to arithmetic theories and formulas with any finite number of
parameters. Its theorem `models_uniformReflectionSchema_iff` says that
for every tuple of values, provability after numeral substitution implies
that the formula holds at that tuple.

Our [reflection_iff](TimeTravelZF/BoundaryTheoryReflection.lean) uses the
same quantifier pattern. Since the source theory is set theory, the
[translation](TimeTravelZF/Translation.lean) expresses arithmetic on the
natural numbers inside set theory. We also quantify explicitly over the
proof code. For a fixed tuple, let $P(p)$ say that $p$ codes a proof of
the translated instance, and let $A$ be the arithmetic conclusion. Then

$$
\bigl((\exists p\,P(p))\to A\bigr)
\quad\Longleftrightarrow\quad
\forall p\,(P(p)\to A).
$$

This explains the two presentations of an individual reflection instance.
The [uniform PRA certificate](TimeTravelZF/UniformReflection.lean) goes
one step further by verifying a program that produces proofs of all
these instances.

### Primitive recursive arithmetic

[PRA-Prover’s first-order calculus](https://github.com/staroperator/pra-prover/blob/1d45c4fd3bce7ffe2f2a9b33bb6b14c6def1ff77/PRAProver/Metatheory/PRA/Defs.lean)
and [our calculus](TimeTravelZF/Arithmetic.lean) both allow classical
first-order logic, defining equations for primitive recursive functions
and induction restricted to quantifier-free formulas. This restriction
matters because the correctness statement quantifies over all formula
codes. Proving a quantified statement does not require taking that
statement as an induction formula.

PRA-Prover uses a Hilbert calculus. Our proofs are natural deduction
trees. A [Lean pilot](pilot/PRAProver.lean) translates PRA-Prover’s
primitive recursive programs and terms into our syntax, proves that
translation commutes with substitution and reconstructs selected
equations. The [pilot notes](pilot/README.md) explain its scope.

### Zermelo–Fraenkel set theory

For a comparison of proof systems, we need an explicit list of
first-order axioms. FormalizedFormalLogic [defines ZF](https://github.com/FormalizedFormalLogic/Foundation/blob/9167f2d0e383d5ab6bd2ff4af6d00a4eca893de5/Foundation/FirstOrder/SetTheory/ZF/Basic.lean)
by adding Replacement to Zermelo set theory. Mathlib’s
[ZFSet](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/SetTheory/ZFC/Basic.lean)
addresses a different question by constructing a model of sets within Lean.

One difference concerns where a relation must define a function.
FormalizedFormalLogic’s [Replacement schema](https://github.com/FormalizedFormalLogic/Foundation/blob/9167f2d0e383d5ab6bd2ff4af6d00a4eca893de5/Foundation/FirstOrder/SetTheory/Schemata.lean)
requires a unique output for every set. Our
[replacementTemplate](TimeTravelZF/SetAxioms.lean) requires a unique
output only on the set whose image we want. To use the global schema
for a function on a set $a$, assign the empty set to every input outside
$a$. This gives a total function with the same image on $a$. Conversely,
a globally defined function satisfies the local requirement on every
set. Neither direction needs Choice.

**Scope of the comparison.** The comparisons above concern the definitions
and the mathematical statements. Beyond the pilot, this repository has
no Lean proof translating arbitrary community ZF deductions into
[our scripts](TimeTravelZF/SetProof.lean), translating our PRA certificates
into PRA-Prover, or identifying the two libraries’ reflection formulas
under a common coding. The verified reduction uses this repository’s
proof checkers.

## Reproducing the checks

```sh
git clone --recurse-submodules https://github.com/hcsoso/pra-reflection-zf-inaccessibles.git
cd pra-reflection-zf-inaccessibles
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
possible comparison with initial control $3N+2$ for budget $N$. The direct replay uses no
transfer of termination from that game.

[Development notes](DEVELOPMENT.md) preserve the earlier proof stages,
including interim gaps and alternative approaches.
