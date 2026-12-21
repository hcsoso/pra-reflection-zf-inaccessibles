import TimeTravelZF.CertificatePackedRename

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots substCons substNum substArgs substExpr replace substExtend)
open Parameter (Slot recursion)
open ClaimCode.Path.ArithmeticRead (direct)
variable {n m j d : Nat} (ρ : Fin n → Term d)
set_option maxHeartbeats 2000000


open ClaimCode.Path (raised)
open ClaimCode.Path.Fusion (lifted)

theorem substWidth (v : Term n) (j : Nat) :
    (Pattern.width v j).subst ρ = Pattern.width (v.subst ρ) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (Term.unary .succ (Pattern.width v j)).subst ρ =
      Term.unary .succ (Pattern.width (v.subst ρ) j)
    rw [Term.subst_unary,ih]


theorem subDirect (v : Fin m → Term n) :
    replace ρ (direct v) = direct (fun i => (v i).subst ρ) := by
  funext k i
  cases k with
  | zero => rfl
  | succ k => simp only [replace,direct,lifted,raised,Term.subst_binary,substWidth,Term.subst_zero]

theorem compose {r : Nat} (s : Slot r) (u : Fin r → Term n) :
    slot ρ (slot u s) = slot (fun i => (u i).subst ρ) s := by
  unfold slot
  simp only [PRA.Specialize.termComp]

theorem idSlot (s : Slot n) : slot Term.var s = s := by
  simp only [slot,Term.subst_var]

theorem slotForm (s : Slot n) (v : Fin m → Term n) (A : Formula m) :
    (s.form (direct v) A).subst ρ =
      (slot ρ s).form (direct (fun i => (v i).subst ρ)) A := by
  rw [subForm,subDirect]

theorem plain (v : Fin m → Term n) (A : Formula m) :
    (Pattern.form (direct v) A).subst ρ =
      Pattern.form (direct (fun i => (v i).subst ρ)) A := by
  rw [Pattern.substForm,subDirect]

end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename