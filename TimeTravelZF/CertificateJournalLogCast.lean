import TimeTravelZF.CertificateJournalPreserve

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.JournalExtension
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (freshOk up)
open Recover (fresh)
variable {n : Nat} {Δ : List (Formula n)} {w g m h p a e t : Term n}
set_option maxHeartbeats 1600000

open FamilyCode (logged inspectAtom inspectAtomOk)
open Template.Standard (Admissible)
variable {Γ : List (Formula 2)} {σ τ : Pattern.Slots 2 29} {u l x r b : Term 2}

def changeBook (p a : Term n) {l t : Term n} (e : Proof Δ (.eq l t)) :
    Proof Δ (.eq (book l p a) (book t p a)) :=
  mapTwo .nodeCode (.refl _) (pairMove 3
    (memberMove (mapTwo Shift.expr e (.refl _))) (.refl _))

def atLog (v : Admissible Γ σ u) (r b : Term 2) (h : Proof Γ (.eq (σ 0 10) l)) :
    Proof Γ (.eq (logged σ r b) (book l (Assembly.neg (inspectAtom r σ)) b)) := by
  have eq : Proof Γ (.eq (σ 1 10) (up l)) :=
    (v.stable.shift 0 0 (Nat.le_refl _) 10).symmEq.eqTrans
      ((Walk.Action.shiftTerm _ _).symmEq.eqTrans (mapTwo Shift.expr h (.refl _)))
  exact mapTwo .nodeCode (.refl _) (pairMove 3 (memberMove eq) (.refl _))

def guardOk (v : Admissible Γ σ u) (gate : Proof Γ (symbolOk .one r)) :
    Proof Γ (well (.unary .succ u) (Assembly.neg (inspectAtom r σ))) :=
  negOk (inspectAtomOk v.valid gate)

def atNext (v : Admissible Γ τ u) (σ : Pattern.Slots 2 29)
    (r b : Term 2) (h : Proof Γ (.eq (τ 0 10) (appended l x))) :
    Proof Γ (.eq (book (appended l x) (Assembly.neg (inspectAtom r σ)) b)
      (logged τ r b)) :=
  (atLog v r b h).symmEq

end TimeTravelZF.Arithmetic.Certificate.JournalExtension
