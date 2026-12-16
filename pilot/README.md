# PRA-Prover comparison

This optional check uses [staroperator/pra-prover](https://github.com/staroperator/pra-prover/tree/1d45c4fd3bce7ffe2f2a9b33bb6b14c6def1ff77)
at revision `1d45c4fd3bce7ffe2f2a9b33bb6b14c6def1ff77`.
Both projects use Lean 4.36.0. From this repository's root, after
`lake build`, run `./pilot/check.ps1 -Source <checkout>` in PowerShell.
The script compiles only the upstream arithmetic definitions and the pilot.

## Can the upstream syntax simplify reconstruction?

On a leaf, both child lookups must be discarded even if the table
contains unrelated nonzero entries. On a binder only the first survives.
On a pair the two values must remain distinct whenever the inputs differ.

The native [selector proofs](../TimeTravelZF/TripAgreementProofTreePathMasks.lean)
cover all these cases. The comparison uses the left selector because it
has to handle all three tag tests. In PRAProver.lean, program translates
all five upstream primitive recursive constructors. Test.pack converts
the function of argument positions to our explicit argument list.
The recursion order already agrees. The lemma subst proves that translation
commutes with simultaneous term substitution. The definition compose
builds our PRA derivation for the translated composition equation.

The upstream conditional and nested selector translate to our firstChild.
The checkedLeft derivation applies this to every proved child equation.
In particular terminalRead proves that the compiled lookup returns zero
on a leaf. Both routes use the same local tag reasoning. The external
syntax adds a substitution and compilation proof, and removes no native
proof obligation in this test. This is a comparison of proof requirements.
No runtime speedup is claimed.

## What else could be reused?

* Library/Tactic implements rewriting, induction and witness synthesis
  for the upstream language. These tactics expect its own goals.
* Metatheory/PRA/Conservative.lean gives proof_iff_qfProof for
  quantifier-free conclusions. Witness.lean gives exists_primrec_witness
  for existential conclusions with quantifier-free matrix. Its result is
  an existential in Prop. An explicit algorithm on proof codes and an
  internal verification of that algorithm remain necessary here.
* Metatheory/Core/Checker/Correctness.lean concerns the core checker.
  The upstream Hilbert proof predicate and our natural deduction trees
  have different rules and representations. The pilot translates terms
  and reconstructs equations in the local calculus. It makes no claim
  to convert arbitrary upstream proofs.
* Library/FOL/SetTheory/RelativeConsistency contains a constructibility
  and Choice application. It would require a comparison of set calculi.
  No Choice result is used here.

The source review included a scan for placeholders in Metatheory.
Only the imported definitions and pilot were compiled for this check.
The optional pilot prints its own axiom dependencies. The main build
imports no external pilot modules.
