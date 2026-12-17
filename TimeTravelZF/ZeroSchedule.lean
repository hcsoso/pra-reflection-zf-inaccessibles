import TimeTravelZF.ZeroStages
import TimeTravelZF.InaccessibleDecode
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Zero.PR
variable {N x k len i : Nat}

open Prefixes

/-- The new stopping scheme supplies budget N+1. Run the source at N. -/
def extract (g : Program 3) : Program 3 :=
  let i : Program 3 := .proj 2
  let state := g.apply₃ (Program.succ.apply₁ i) (pred.apply₁ (.proj 0)) (.proj 1)
  Batch.readMove.apply₂ (rightCode.apply₁ state) i

def translator (f : Program 3) := extract (stage f)

theorem selectAt (g : Program 3) (p : Nat) (s : Game.State) (l : List Move)
    (st : g.eval (three (i+1) N p) = packed s l) (lt : i < l.length) :
    (extract g).eval (three (N+1) p i) = l[i].code := by
  simp only [extract,app₂,app₁,app₃,project,first₃,second₃,last₃,eval_pred,Nat.add_sub_cancel]
  change Batch.readMove.eval (two (rightCode.eval (Fin.cases
    (g.eval (three (i+1) N p)) Fin.elim0)) i) = _
  rw [st,packed,eval_rightCode,unpair_pair]
  exact read l i lt

theorem evalTranslator {f : Program 3} {p : Nat}
    (legal : Game.legalCode N ((history .nodeCode f).eval (three (i+1) N p)) = true) :
    (translator f).eval (three (N+1) p i) = (schedule N (source f N p) i).code := by
  obtain ⟨l,eq,_,s,ok⟩ := Game.legalCode_iff.mp legal
  obtain ⟨order,st⟩ := stages (Game.decodeHistory_some.mpr eq) ok
  have lt : i < (translate N l).length := by
    have lo := (encode_size N (Game.seed N) l).1
    have len : l.length = i+1 := by rw [order]; simp [first]
    rw [translate,List.length_cons]
    omega
  refine (selectAt _ _ _ _ st lt).trans ?_
  rw [schedule,← order,List.getElem?_eq_getElem lt]
  rfl

def snocCode : Program 2 := nodeCode.apply₂ (.proj 1) (.proj 0)

theorem evalSnoc (l : List Move) (m : Move) :
    snocCode.eval (two (tape l) m.code) = tape (l ++ [m]) := by
  rw [snocCode,app₂,project,project,first₂,last₂,eval_nodeCode]
  simp [tape]

theorem output {f : Program 3} {p : Nat}
    (ok : ∀ j ≤ i, Game.legalCode N ((history .nodeCode f).eval (three j N p)) = true) :
    (history snocCode (translator f)).eval (three i (N+1) p) =
      tape (first (schedule N (source f N p)) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history_succ,ih (fun j le => ok j (Nat.le_succ_of_le le)),
      evalTranslator (ok (i+1) (Nat.le_refl _)),evalSnoc]
    simp [first,List.range_succ]

theorem transfer {f : Program 3} {p : Nat}
    (ok : ∀ j ≤ i, Game.legalCode N ((history .nodeCode f).eval (three j N p)) = true) :
    legalCode 0 (N+1) ((history snocCode (translator f)).eval (three i (N+1) p)) = true := by
  obtain ⟨l,eq,pos,s,runOK⟩ := Game.legalCode_iff.mp (ok i (Nat.le_refl _))
  have order := (stages (Game.decodeHistory_some.mpr eq) runOK).1
  rw [output ok]
  exact legalCode_iff.mpr ⟨_,rfl,prefixOK (by rw [← order]; exact ⟨pos,s,runOK⟩)⟩

theorem previous {f : Program 3} {p : Nat}
    (ok : Game.legalCode N ((history .nodeCode f).eval (three (i+1) N p)) = true) :
    Game.legalCode N ((history .nodeCode f).eval (three i N p)) = true := by
  rw [← Game.result_iff,history_succ,eval_nodeCode,Game.result_node] at ok
  rw [← Game.result_iff]
  cases e : Game.resultAt N ((history .nodeCode f).eval (three i N p)) with
  | none => simp [e,Game.resume] at ok
  | some _ => rfl

theorem singlePrefix {f : Program 3} {p : Nat}
    (ok : Game.legalCode N ((history .nodeCode f).eval (three i N p)) = true) :
    legalCode 0 (N+1) ((history snocCode (translator f)).eval (three i (N+1) p)) = true := by
  apply transfer
  intro j le
  induction le with
  | refl => exact ok
  | step _ ih => exact ih (previous ok)

end Zero.PR
end TimeTravelZF.Inaccessible
