import TimeTravelZF.RowInversion

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

def rowCall (N : Nat) (s : State) (Γ : Ctx) (xs : Slots) (w : Frame) :
    Tree → Option Resumption
  | .bankMember b x => do
    let mem ← xs[slot (.mem x b) Γ]?
    let value ← rowRead false mem.2
    callWith N s Γ xs (.exN (.row (.var 0) x)) value
  | .rowDown x y a => do
    let mem ← xs[slot (.mem y x) Γ]?
    let value ← rowRead true mem.2
    callWith N s Γ xs (lowerRow a y) value
  | .rowUp x i j => do
    let head ← xs[slot (.row i x) Γ]?
    let value ← smaller (j.eval w.nums) head.2
    callWith N s Γ xs (supply j x) value
  | _ => none

def RowLeaf : Tree → Prop
  | .bankMember .. | .rowDown .. | .rowUp .. => True
  | _ => False

theorem row_correct {N pc : Nat} {s : State} {L : Ledger} {test : EntryTest}
    {P : List Site} {t : Tree} {Γ : Ctx} {xs : Slots} {w : Frame} {moves : List Move}
    (ok : run N (seed N) moves = some s)
    (h : Active P test N L s t Γ w xs pc) (leaf : RowLeaf t) :
    ∃ c, rowCall N s Γ xs w t = some c ∧ Delivered N (entry P test) L moves c := by
  have valid := h.checked
  cases t <;> try exact False.elim leaf
  all_goals simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at valid
  case bankMember b x =>
    obtain ⟨_,_,bank⟩ := slotEvidence h.typed h.valid valid.1.1
    obtain ⟨_,slotOk,mem⟩ := slotEvidence h.typed h.valid valid.1.2
    obtain ⟨e,read,v⟩ := bankRead (w := w) (i := x) (y := atRef s w b) ok bank mem
    obtain ⟨c,exec,d⟩ := h.invoke ok valid.2 v
    exact ⟨c,by simp [rowCall,slotOk,read,exec],d⟩
  case rowDown x y a =>
    obtain ⟨_,_,head⟩ := slotEvidence h.typed h.valid valid.1.1.2
    obtain ⟨_,slotOk,mem⟩ := slotEvidence h.typed h.valid valid.1.2
    simp only [onBoard,actual,close,Expr.read_values] at head
    obtain ⟨e,read,v⟩ := lowerRead (w := w) (i := y) (q := a) (y := atRef s w x) ok head mem
    obtain ⟨c,exec,d⟩ := h.invoke ok valid.2 v
    exact ⟨c,by simp [rowCall,slotOk,read,exec],d⟩
  case rowUp x i j =>
    obtain ⟨_,slotOk,head⟩ := slotEvidence h.typed h.valid valid.1.1.2
    obtain ⟨_,_,less⟩ := slotEvidence h.typed h.valid valid.1.2
    obtain ⟨e,read,v⟩ := smaller_correct (t := j) (saturated_run ok) head (lt_iff.mp less).1
    obtain ⟨c,exec,d⟩ := h.invoke ok valid.2 v
    exact ⟨c,by simp [rowCall,slotOk,read,exec],d⟩

end TimeTravelZF.Aux.Replay
