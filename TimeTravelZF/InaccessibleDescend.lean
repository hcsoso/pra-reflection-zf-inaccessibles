import TimeTravelZF.InaccessibleSeed
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping

namespace Machine

def current := rightCode.apply₁ (Program.proj (n := 3) 1)
def dots := leftCode.apply₁ current
def graph := leftCode.apply₁ (rightCode.apply₁ current)
def rest := rightCode.apply₁ (rightCode.apply₁ current)
def marks := leftCode.apply₁ rest
def pin := rightCode.apply₁ (rightCode.apply₁ rest)
def arg : Program 3 := .proj 2

def permitted (n : Nat) : Program 3 :=
  let width := Program.add.apply₂ (constNat 3 n) (Lists.size.apply₁ dots)
  let edge := pairCode.apply₂ arg (pred.apply₁ pin)
  let below := Lists.member.apply₂ (rightCode.apply₁ graph) edge
  ifLt arg width (ifZero.apply₃ pin (constNat 3 1) below) (constNat 3 0)

theorem edgeTest (b : Board) (i j : Nat) :
    Lists.member.eval (two (listCode edgeCode b.graph.down) (pair i j)) = 1 ↔
      b.below i j = true := by
  rw [Lists.eval_member,Board.below,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨x,y⟩,h,e⟩
    have eq := congrArg unpair e
    simp only [edgeCode,unpair_pair] at eq
    exact eq ▸ h
  · exact fun h => ⟨_,h,rfl⟩

theorem permittedOK (n N : Nat) (s : State) (x : Nat) :
    (permitted n).eval (three N s.code x) = 1 ↔
      x < s.now.width n ∧ s.now.pointer.all (s.now.below x) = true := by
  simp only [permitted,arg,pin,graph,rest,dots,current,eval_ifLt,app₁,app₂,app₃,project,
    second₃,last₃,eval_constNat,State.code,Board.code,Game.graphCode,eval_leftCode,
    eval_rightCode,unpair_pair,eval_pred,eval_pairCode,Lists.eval_size,eval_add,
    eval_ifZero,Board.width]
  split
  next lt =>
    cases e : s.now.pointer <;> simp [lt,optionNatCode,edgeTest]
  next ge => simp [ge]

def reset : Program 3 :=
  let archive := leftCode.apply₁ (Program.proj (n := 3) 1)
  let ctl := pairCode.apply₂ (.proj 0) (Program.succ.apply₁ arg)
  let b := pairCode.apply₂ dots (pairCode.apply₂ graph (pairCode.apply₂ marks ctl))
  pairCode.apply₂ archive b

theorem resetOK (N : Nat) (s : State) (x : Nat) :
    reset.eval (three N s.code x) =
      ({s with now := {s.now with counter := N,pointer := some x}} : State).code := by
  simp only [reset,marks,rest,graph,dots,current,arg,app₁,app₂,project,first₃,second₃,last₃,
    State.code,Board.code,eval_pairCode,eval_leftCode,eval_rightCode,unpair_pair]
  rfl

def descendCode (n : Nat) := ifOne (permitted n) (Program.succ.apply₁ reset) (constNat 3 0)

theorem descendOK (n N : Nat) (s : State) (x : Nat) :
    (descendCode n).eval (three N s.code x) = saved (descend n N s x) := by
  simp only [descendCode,eval_ifOne,permittedOK,app₁,resetOK,eval_constNat]
  split
  next h => simp [descend,guard,h,saved] <;> rfl
  next h => simp [descend,guard,h,saved] <;> rfl

end Machine
end TimeTravelZF.Inaccessible
