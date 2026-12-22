import TimeTravelZF.CertificateSessionMinimumSeedProposalBookClosure
import TimeTravelZF.CertificateSessionMinimumSeedProposalBookNumeric

set_option autoImplicit false
set_option maxRecDepth 9000
namespace TimeTravelZF.Arithmetic.Certificate
open Program Stopping PRLogic Coding Inaccessible.Induction
open Inaccessible.Induction.Transfer
open MinimumFold.Pack.Physical.Setup
open Uniform (law unaryLaw atArity)

/-- The variable rules are closed derivations in the same finite catalogue
    as the arithmetic operations. No premise about a controller remains. -/
theorem uniformReflection (k : Nat) : Results k :=
  Restricted.WithParts.reduceEntries k ⟨13, by decide⟩ ⟨14, by decide⟩ rfl rfl

/-- A single primitive recursive generator works at all declared arities.
    Its restriction to the least arity has a second checked PRA proof. -/
theorem reflectionCertificates (k : Nat) :
    ∃ (F : Program 2) (p q : Nat),
      PRAEvidence.checker.eval
        (three 0 (formula (law (Checked.checker k) (Target.statement k) F)) p) = 1 ∧
      PRAEvidence.checker.eval (three 0 (formula (unaryLaw (Checked.checker k)
        (atArity (Target.statement k)) (atArity F))) q) = 1 :=
  PRAEvidence.certificates (uniformReflection k)

/-- One input suffices when the number of free slots is read from the formula. -/
theorem reflectionGenerator (k : Nat) :
    ∃ (F : Program 1) (q : Nat),
      PRAEvidence.checker.eval (three 0 (formula (unaryLaw (Checked.checker k)
        (atArity (Target.statement k)) F)) q) = 1 :=
  PRAEvidence.unary (uniformReflection k)

end TimeTravelZF.Arithmetic.Certificate
