import TimeTravelZF.BoundaryTIClock
import TimeTravelZF.SpecializeSyntax
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve.History
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c N p t h : Term n}

namespace Countdown
open HistoryInduction (Family member more progressive nonempty)
open Merge Generate.Command
set_option maxHeartbeats 550000

variable {m : Nat} {A : Formula (n+1)}
open PRA.Specialize


def lifted (A : Formula (n+1)) : Formula (n+2) :=
  A.rename (Fin.cases 0 (fun i => i.succ.succ))

def bad (k : Nat) (A : Formula (n+1)) (b h : Term n) :=
  Formula.conj (legalAt k b h) (.conj (live k b h) (A.instantiate (count k b h)).neg)

def family (k : Nat) (A : Formula (n+1)) (b : Term n) : Family n where
  budgetPred := b
  property := .conj (live k (rise b) (.var 0))
    ((lifted A).instantiate (count k (rise b) (.var 0))).neg

theorem openMember (k : Nat) (A : Formula (n+1)) (b h : Term n) :
    (member (language k) (family k A b)).instantiate h = bad k A b h := by
  change (bad k (lifted A) (rise b) (.var 0)).subst (Fin.cases h Term.var) = _
  simp only [bad,legalAt,live,count,boardAt,Frame.fuel,controls,result,resultAt,Deduction.state,
    fst,snd,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
    dropRise,Term.subst,Fin.cases_zero,Specialize.instantiate]
  have e : (lifted A).subst (lift (Fin.cases h Term.var)) = A := by
    unfold lifted
    rw [Formula.subst_rename]
    have u : lift (Fin.cases h Term.var) ∘
        (Fin.cases 0 (fun i => i.succ.succ) : Fin (n+1) → Fin (n+2)) = Term.var := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [u,Formula.subst_var]
  rw [e]

theorem openNext (k : Nat) (A : Formula (n+1)) (b : Term n) (t : Term (n+1)) :
    ((member (language k) (family k A b)).rename (Fin.cases 0 (fun i => i.succ.succ))).instantiate t =
      bad k (lifted A) (rise b) t := by
  unfold Formula.instantiate
  rw [Formula.subst_rename]
  have same : (Fin.cases t Term.var) ∘
      (Fin.cases 0 (fun i => i.succ.succ) : Fin (n+1) → Fin (n+2)) =
      Fin.cases t (fun i => Term.var i.succ) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [same]
  let σ : Fin (n+1) → Term (n+1) := Fin.cases t (fun i => Term.var i.succ)
  have stay : (rise b).subst σ = rise b := by
    unfold rise
    rw [Term.subst_rename,← Term.subst_var (b.rename Fin.succ),Term.subst_rename]
    rfl
  have e : (lifted A).subst (lift σ) = lifted A := by
    unfold lifted
    rw [Formula.subst_rename,← Formula.subst_var (A.rename _),Formula.subst_rename]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  change (bad k (lifted A) (rise b) (.var 0)).subst σ = _
  simp only [bad,legalAt,live,count,boardAt,Frame.fuel,controls,result,resultAt,Deduction.state,
    fst,snd,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
    stay,Term.subst,Specialize.instantiate,e]
  rfl

end Countdown

end TimeTravelZF.Inaccessible.Induction
