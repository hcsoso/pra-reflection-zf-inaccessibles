import TimeTravelZF.InaccessibleStamp
import TimeTravelZF.InaccessibleClosure
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

def commit (n N : Nat) (s : State) (c : Bool) (p : Plan) : State :=
  ⟨s.pages ++ [s.now],(enlarged n N s c p).close n s.now.graph.same (s.now.graph.down ++ p.2.2)⟩

theorem birth_eq (n N : Nat) (s : State) (c : Bool) (a : Birth) :
    birth n N s c a = (s.now.plan n a).map (commit n N s c) := by
  simp only [birth,bind]
  cases s.now.plan n a with
  | none => rfl
  | some p => obtain ⟨i,r,es⟩ := p; rfl

def savePage : Program 3 := Lists.append.apply₂ pages (nodeCode.apply₂ current (constNat 3 0))

theorem pageOK (N : Nat) (s : State) (x : Nat) :
    savePage.eval (three N s.code x) = listCode Board.code (s.pages ++ [s.now]) := by
  simp only [savePage,pages,current,app₁,app₂,project,second₃,State.code,eval_leftCode,
    eval_rightCode,unpair_pair,eval_constNat,eval_nodeCode]
  exact Lists.eval_append Board.code s.pages [s.now]

def extras : Program 3 := Lists.append.apply₂ (rightCode.apply₁ graph) arrows

theorem extrasOK (N : Nat) (s : State) (c : Bool) (p : Plan) :
    extras.eval (three N s.code (label c p)) = Diagram.edges (s.now.graph.down ++ p.2.2) := by
  simp only [extras,graph,current,arrows,spec,arg,label,planCode,app₁,app₂,project,second₃,
    last₃,State.code,Board.code,Game.graphCode,eval_leftCode,eval_rightCode,unpair_pair]
  exact Lists.eval_append _ _ _

def finish (close fresh : Program 3) :=
  pairCode.apply₂ savePage (close.apply₃ fresh (leftCode.apply₁ graph) extras)

theorem finishOK (close fresh : Program 3) (N : Nat) (s : State) (c : Bool) (p : Plan) :
    (finish close fresh).eval (three N s.code (label c p)) =
      pair (listCode Board.code (s.pages ++ [s.now]))
        (close.eval (three (fresh.eval (three N s.code (label c p)))
          (Diagram.edges s.now.graph.same) (Diagram.edges (s.now.graph.down ++ p.2.2)))) := by
  rw [finish,app₂,pageOK,app₃,extrasOK,eval_pairCode]
  have same : (leftCode.apply₁ graph).eval (three N s.code (label c p)) =
      Diagram.edges s.now.graph.same := by
    simp only [graph,current,app₁,project,second₃,State.code,Board.code,Game.graphCode,
      eval_rightCode,eval_leftCode,unpair_pair,Diagram.edges]
  rw [same]

def commitCode (n : Nat) := finish (closeBoard n) (enlargeCode n)

theorem commitOK (n N : Nat) (s : State) (c : Bool) (p : Plan) :
    (commitCode n).eval (three N s.code (label c p)) = (commit n N s c p).code := by
  rw [commitCode,finishOK,enlargeOK,closeOK]
  rfl

/-- The third input stores a continuation flag and a raw birth instruction. -/
def execute (planner : Program 2) (update : Program 3) :=
  let result := planner.apply₂ current (rightCode.apply₁ arg)
  let details := pairCode.apply₂ continued (pred.apply₁ result)
  ifZero.apply₃ result (constNat 3 0) (Program.succ.apply₁ (update.apply₃ (.proj 0) (.proj 1) details))

theorem executeOK (planner : Program 2) (update : Program 3) (N : Nat) (s : State)
    (c : Bool) (i : Nat) :
    (execute planner update).eval (three N s.code (pair (boolCode c) i)) =
      let res := planner.eval (two s.now.code i)
      if res = 0 then 0 else update.eval (three N s.code (pair (boolCode c) (res-1))) + 1 := by
  simp only [execute,current,continued,arg,app₃,app₂,app₁,project,first₃,second₃,last₃,
    State.code,eval_leftCode,eval_rightCode,unpair_pair,eval_ifZero,eval_pred,
    eval_constNat,eval_pairCode,successor]

def birthCode (n : Nat) := execute (plan n) (commitCode n)

theorem birthOK (n N : Nat) (s : State) (c : Bool) (i : Nat) :
    (birthCode n).eval (three N s.code (pair (boolCode c) i)) =
      saved ((decodeBirth i).bind (birth n N s c)) := by
  rw [birthCode,executeOK,planOK]
  cases decodeBirth i with
  | none => rfl
  | some a =>
    simp only [Option.bind_some,birth_eq]
    cases s.now.plan n a with
    | none => rfl
    | some p =>
      simp only [Option.map_some,optionNatCode,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      exact congrArg Nat.succ (commitOK n N s c p)

end Machine
end TimeTravelZF.Inaccessible
