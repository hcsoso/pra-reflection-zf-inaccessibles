import TimeTravelZF.CertificateSessionMinimumTwin

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program PRLogic PRA Scan Assembly HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (HistoryRow)
variable {n : Nat} {Δ : List (Formula n)} {L : Language}

/-- A genuine width-zero proof cannot be accepted at a positive width.
    This lets an existing checker enforce a second check without changing
    its rules or assuming that a malformed code is rejected. -/
def dummy (L : Language) (n : Nat) :=
  let G := ClaimCode.Path.fromEnv (Δ := []) (nilEnv (Term.zero (n := n)))
  (Template.Standard.closed G (Proof.refl (Term.zero (n := 0)))).history L

def dummyRead (L : Language) {Δ : List (Formula n)} :
    Proof Δ (.eq (Scan.read (rules L).scanner (dummy L n).code)
      (seq .zero .zero (Pattern.form Template.Standard.noSlots (.eq .zero .zero)))) := by
  match Δ with
  | [] => exact (dummy L n).check
  | A :: Γ => exact PRA.under A (dummyRead (Δ := Γ) L)

def locked (L : Language) (flag code : Term n) :=
  RootCode.guardTerm flag code (dummy L n).code

def unlock {flag code w g a : Term n}
    (read : Proof Δ (.eq (Scan.read (rules L).scanner (locked L flag code))
      (seq (.unary .succ w) g a))) : Proof Δ (.eq flag .one) := by
  refine TreeScan.Orient.split (.eq flag .one) (.logical (.premise .zero)) ?_
  let Γ := (Formula.eq flag .one).neg :: Δ
  have h : Proof Γ (Formula.eq flag .one).neg := .logical (.premise .zero)
  have e := (mapOne (course (Scan.step (rules L).scanner))
    (RootCode.no code (dummy L n).code h)).eqTrans (dummyRead L)
  have v := (PRA.under (Formula.eq flag .one).neg read).symmEq.eqTrans e
  have z := ((pairFields.tailNode _ _).symmEq.eqTrans (mapOne tailP v)).eqTrans
    (pairFields.tailNode _ _)
  exact .absurd (.impElim (.succNotZero w) z)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold
