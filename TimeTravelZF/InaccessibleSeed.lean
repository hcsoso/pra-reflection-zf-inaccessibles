import TimeTravelZF.InaccessibleReplay
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping

namespace Machine

/-- Compile the fixed finite edge table structurally. Only the slot
indices themselves are written as unary constants. -/
def edges : Dots.Edges → Program 1
  | [] => constNat 1 0
  | (x,y) :: es => nodeCode.apply₂ (pairCode.apply₂ (constNat 1 x) (constNat 1 y)) (edges es)

theorem evalEdges (es : Dots.Edges) (ρ : Fin 1 → Nat) :
    (edges es).eval ρ = listCode edgeCode es := by
  induction es with
  | nil => rfl
  | cons xy es ih =>
    obtain ⟨x,y⟩ := xy
    rw [edges,app₂,app₂,eval_constNat,eval_constNat,eval_pairCode,ih,eval_nodeCode]
    rfl

def table (n : Nat) := (seed n 0).now.graph

theorem invariant (n N : Nat) : (seed n N).now.graph = table n := rfl

def init (n : Nat) : Program 1 :=
  let zero := constNat 1 0
  let graph := pairCode.apply₂ (edges (table n).same) (edges (table n).down)
  let controls := pairCode.apply₂ (.proj 0) zero
  let body := pairCode.apply₂ graph (pairCode.apply₂ zero controls)
  pairCode.apply₂ zero (pairCode.apply₂ zero body)

theorem initOK (n N : Nat) : (init n).eval (Fin.cases N Fin.elim0) = (seed n N).code := by
  simp only [init,app₂,project,Fin.cases_zero,evalEdges,eval_constNat,eval_pairCode]
  rfl

end Machine
end TimeTravelZF.Inaccessible
