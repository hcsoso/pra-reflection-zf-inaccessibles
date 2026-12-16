import TimeTravelZF.AuxTree
import TimeTravelZF.GroundInstance

set_option autoImplicit false

namespace TimeTravelZF.Aux
open Arithmetic Arithmetic.Stopping Coding

def compileTree (p : Nat) : Option Tree := (compileCode p).map Der.erase

theorem compileTree_exact (p : Nat) :
    Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1 ↔
      ∃ t, compileTree p = some t ∧ t.check 0 0 [] = true := by
  rw [accepted]
  unfold compileTree
  cases compileCode p with
  | none => simp
  | some d => exact ⟨fun _ => ⟨d.erase,rfl,d.checked⟩, fun _ => rfl⟩

theorem compileTree_checked {p : Nat} {t : Tree} (h : compileTree p = some t) :
    t.check 0 0 [] = true := by
  obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact d.checked

namespace ArithTransfer
open F Rows Signed

def signedTree (p : Nat) (A : Formula) (xs : List Nat)
    (scope : A.arity ≤ xs.length)
    (ok : Program.checkZF.eval (two p (sentenceCode A xs)) = 1) : Tree :=
  (checkedSigned p A xs scope ok).erase

theorem signedTree_checked (p : Nat) (A : Formula) (xs : List Nat)
    (scope : A.arity ≤ xs.length)
    (ok : Program.checkZF.eval (two p (sentenceCode A xs)) = 1) :
    (signedTree p A xs scope ok).check 0 0 [(includeSigned (replace (params xs) A)).neg] = true :=
  (checkedSigned p A xs scope ok).checked
end ArithTransfer

example : selectEvidence [.roof 0,.roof 0] [.roof 0,.roof 0] [7,8] = some [7,7] := by decide

end TimeTravelZF.Aux
