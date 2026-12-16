import TimeTravelZF.BookReach

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
open Source.Clause (symmClosed congrClosed)

def widthAt : Nat → Nat
  | 4 => 7
  | 5 => 5
  | _ => 0

def startAt (j : Nat) : Site := ⟨interior j,widthAt j,0,(book j).ctx⟩

theorem closedValid {A : F} (d : Source.Closed A) (fit : A.Fits 0 0) :
    Site.Valid ⟨Replay.lower d.proof [A],0,0,[A]⟩ := by
  refine ⟨lower_normal _ _,lower_checked d.valid ?_⟩
  intro B h
  obtain rfl := List.mem_singleton.mp h
  exact fit

theorem savedValid (w : Replace.Saved) (scope : Scoped w.width 0 w.gamma) :
    Site.Valid ⟨Replay.lower w.tree.erase w.gamma,w.width,0,w.gamma⟩ :=
  ⟨lower_normal _ _,lower_checked w.tree.checked scope⟩

set_option maxRecDepth 4000 in
theorem fixedValid (j : Nat) (lt : j < 13) : (startAt j).Valid := by
  match j with
  | 0 => exact closedValid Source.diagonalLeaf (by unfold F.Fits; decide)
  | 1 => exact closedValid symmClosed (by unfold F.Fits; decide)
  | 2 => exact closedValid (congrClosed .eq) (by unfold F.Fits; decide)
  | 3 => exact closedValid (congrClosed .mem) (by unfold F.Fits; decide)
  | 4 =>
    apply savedValid Replace.rawBook
    intro B h
    simp only [Replace.rawBook,List.mem_cons,List.not_mem_nil] at h
    rcases h with rfl | rfl | h <;> first | contradiction | unfold F.Fits; decide
  | 5 =>
    apply savedValid Replace.joinBook
    intro B h
    simp only [Replace.joinBook,List.mem_cons,List.not_mem_nil] at h
    rcases h with rfl | rfl | rfl | h <;> first | contradiction | unfold F.Fits; decide
  | j+6 =>
    apply closedValid (Ax.leaf j)
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => unfold F.Fits; decide
    | _+7 => omega

theorem catalogueValid {j : Nat} {p : List Bool} (h : (j,p) ∈ catalogue) :
    ∃ z, Reach (startAt j) p z ∧ z.Valid := by
  obtain ⟨lt,mem⟩ := (listed j p).mp h
  obtain ⟨z,hz⟩ := reachable mem (widthAt j) 0 (book j).ctx
  exact ⟨z,hz,hz.valid (fixedValid j lt)⟩

theorem extendPath {j : Nat} {p : List Bool} {side : Bool} {z y : Site}
    (lt : j < 13) (h : Reach (startAt j) p z) (edge : Reach z [side] y) :
    (j,p ++ [side]) ∈ catalogue :=
  (listed _ _).mpr ⟨lt,(h.append edge).mem⟩
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
