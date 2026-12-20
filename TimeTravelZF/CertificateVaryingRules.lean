import TimeTravelZF.CertificateVaryingRow
import Lean.Elab.Tactic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
open Aux

theorem transport {I : Type} {k : Nat} {env : I → Fin k → Nat}
    (a b : I → Nat) (G H : I → Ctx)
    (e : ∀ j, Der (a j) (b j) (G j) = Der (a j) (b j) (H j))
    (p : ∀ j, Der (a j) (b j) (H j)) (same : ∀ j, G j = H j)
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => ((e j).mpr (p j)).erase) := by
  have h : (fun j => ((e j).mpr (p j)).erase) = fun j => (p j).erase :=
    funext fun j => BinderCode.eraseMpr _ _ (same j)
  rw [h]
  exact u

theorem sameAddress {I : Type} {n : Nat} (env : I → Fin n → Nat) (t : Tree)
    (U : I → Tree) (e : ∀ j Γ, Aux.Replay.Numeric.Source.Quote.addr (U j) Γ = Aux.Replay.Numeric.Source.Quote.addr t Γ) :
    UniformTree env U := by
  intro G g
  obtain ⟨p,h⟩ := UniformTree.constant env t g
  exact ⟨p,fun j => by rw [e]; exact h j⟩

theorem UniformTree.calculate {I : Type} {n : Nat} (env : I → Fin n → Nat) (a b : Num)
    (e : I → Equation) : UniformTree env (fun j => .calculate a b (e j)) :=
  sameAddress env (.calculate a b .hyp) _ (fun _ _ => rfl)
theorem UniformTree.nonzero {I : Type} {n : Nat} (env : I → Fin n → Nat) (a : Num)
    (e : I → Equation) : UniformTree env (fun j => .nonzero a (e j)) :=
  sameAddress env (.nonzero a .hyp) _ (fun _ _ => rfl)
theorem UniformTree.rowEq {I : Type} {n : Nat} (env : I → Fin n → Nat) (a b : Num) (x : Nat)
    (e : I → Equation) : UniformTree env (fun j => .rowEq a b x (e j)) :=
  sameAddress env (.rowEq a b x .hyp) _ (fun _ _ => rfl)

end TimeTravelZF.Arithmetic.Certificate.Varying