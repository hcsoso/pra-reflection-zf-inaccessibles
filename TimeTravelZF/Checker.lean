import TimeTravelZF.RuleProgram
import TimeTravelZF.AxiomProgram
import TimeTravelZF.EvaluationProof

/-!
# The primitive recursive ZF proof predicate

The same numerical step checks a purported refutation of the empty context
and a proof of a specified closed formula. The final lemmas turn acceptance
of particular inputs into deductions in the object calculus. The uniform
verification of a proof generator in PRA is a further obligation.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic
open Stopping PRLogic

namespace Program

def checkZF : Program 2 := proofZF (Rule.expandProgram axiomCode)
def refuteZF : Program 1 := contradictionTest (Rule.expandProgram axiomCode)

theorem eval_checkZF (p a : Nat) :
    checkZF.eval (two p a) = 1 ↔ ZF.PrfZF p a = true :=
  eval_proofZF _ (Rule.eval_expandProgram axiomCode eval_axiomCode) p a

theorem eval_refuteZF (p : Nat) :
    refuteZF.eval (Fin.cases p Fin.elim0) = 1 ↔ ZF.ContradictionZF p = true :=
  eval_contradictionTest _ (Rule.eval_expandProgram axiomCode eval_axiomCode) p

theorem eval_checkZF_iff (p a : Nat) :
    checkZF.eval (two p a) = 1 ↔
      ∃ d : ZF.Script, ∃ A : ZF.Formula, d.code = p ∧ A.code = a ∧ d.proves A = true :=
  (eval_checkZF p a).trans ZF.prfZF_iff

theorem eval_refuteZF_iff (p : Nat) :
    refuteZF.eval (Fin.cases p Fin.elim0) = 1 ↔
      ∃ d : ZF.Script, d.code = p ∧ d.contradiction = true :=
  (eval_refuteZF p).trans ZF.contradictionZF_iff

end Program

namespace PRA

def unaryAtOne (f : Program 1) (i : Nat) (h : f.eval (Fin.cases i Fin.elim0) = 1) :
    Proof (n := 0) [] (.eq (.unary f (.numeral i)) .one) := by
  have e := evaluationProof f (Fin.cases i Fin.elim0)
  have args : (fun j ↦ Term.numeral (n := 0) (Fin.cases i Fin.elim0 j)) =
      Fin.cases (Term.numeral i) Fin.elim0 := by
    funext j
    exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
  rw [h, args] at e
  exact e

def binaryAtOne (f : Program 2) (i j : Nat) (h : f.eval (two i j) = 1) :
    Proof (n := 0) [] (.eq (.binary f (.numeral i) (.numeral j)) .one) := by
  have e := evaluationProof f (two i j)
  have args : (fun k ↦ Term.numeral (n := 0) (two i j k)) =
      Fin.cases (Term.numeral i) (Fin.cases (Term.numeral j) Fin.elim0) := by
    funext k
    exact Fin.cases rfl (Fin.cases rfl (fun l ↦ Fin.elim0 l)) k
  rw [h, args] at e
  exact e

def arithmeticCertificate (e : Nat) (valid : Signed.FormArith e = true) :
    Proof (n := 0) [] (.eq (.unary .validArith (.numeral e)) .one) :=
  unaryAtOne _ e ((Program.eval_validArith e).mpr valid)

def proofCertificate (p a : Nat) (ok : ZF.PrfZF p a = true) :
    Proof (n := 0) [] (.eq (.binary .checkZF (.numeral p) (.numeral a)) .one) :=
  binaryAtOne _ p a ((Program.eval_checkZF p a).mpr ok)

def refutationCertificate (p : Nat) (ok : ZF.ContradictionZF p = true) :
    Proof (n := 0) [] (.eq (.unary .refuteZF (.numeral p)) .one) :=
  unaryAtOne _ p ((Program.eval_refuteZF p).mpr ok)

end PRA

namespace Stopping

/-- Fix the predicate of contradiction while leaving the strategy and its invariant open. -/
def zfData (legal inv : Program 2) (bound : Program 1) (moves : Program 3) : Data :=
  ⟨⟨.nodeCode, legal⟩, .refuteZF, bound, moves, inv⟩

def conZF : Formula 0 :=
  .all (.neg (.eq (.unary .refuteZF (.var 0)) .one))

theorem conZF_iff : conZF.Holds Fin.elim0 ↔ ¬ ∃ d : ZF.Script, d.contradiction = true := by
  simp only [conZF, Formula.Holds, Formula.neg, Term.eval_unary]
  change (∀ p, ¬ Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) ↔ _
  simp only [Program.eval_refuteZF_iff]
  constructor
  · rintro all ⟨d, ok⟩
    exact all d.code ⟨d, rfl, ok⟩
  · rintro no _ ⟨d, _, ok⟩
    exact no ⟨d, ok⟩

def zfConsistency {legal inv : Program 2} {bound : Program 1} {moves : Program 3}
    (h : (zfData legal inv bound moves).Progress) :
    WithStop ⟨.nodeCode, legal⟩ conZF :=
  Data.consistencyFromProgress _ h

end Stopping
end TimeTravelZF.Arithmetic
