import TimeTravelZF.InaccessibleCarry
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}
namespace Trip
open Diagram
variable (n : Nat) (p b : Board) (k t v : Dot) (j z : Nat)

def fstP (x : Program m) := leftCode.apply₁ x
def sndP (x : Program m) := rightCode.apply₁ x

def count : Program 1 := Lists.size.apply₁ leftCode
def same : Program 1 := fstP (fstP rightCode)
def down : Program 1 := sndP (fstP rightCode)
def credit : Program 1 := fstP (sndP (sndP rightCode))
def history : Program 1 := sndP (sndP (sndP rightCode))
def tick : Program 1 := fstP (sndP rightCode)
def flag : Program 1 := fstP rightCode

theorem countOK : count.eval (Fin.cases p.code Fin.elim0) = p.dots.length := by
  simp only [count,app₁,Board.code,eval_leftCode,unpair_pair,Lists.eval_size]

theorem sameOK : same.eval (Fin.cases p.code Fin.elim0) = Diagram.edges p.graph.same := by
  simp only [same,fstP,app₁,Board.code,Game.graphCode,eval_leftCode,eval_rightCode,
    unpair_pair,Diagram.edges]

theorem downOK : down.eval (Fin.cases p.code Fin.elim0) = Diagram.edges p.graph.down := by
  simp only [down,fstP,sndP,app₁,Board.code,Game.graphCode,eval_leftCode,eval_rightCode,
    unpair_pair,Diagram.edges]

theorem creditOK : credit.eval (Fin.cases k.code Fin.elim0) = k.credit := by
  simp only [credit,fstP,sndP,app₁,Dot.code,eval_leftCode,eval_rightCode,unpair_pair]

theorem histOK : history.eval (Fin.cases k.code Fin.elim0) = listCode id k.hist := by
  simp only [history,sndP,app₁,Dot.code,eval_rightCode,unpair_pair]

theorem tickOK : tick.eval (Fin.cases k.code Fin.elim0) = k.tick := by
  simp only [tick,fstP,sndP,app₁,Dot.code,eval_leftCode,eval_rightCode,unpair_pair]

theorem flagOK : flag.eval (Fin.cases k.code Fin.elim0) = 1 ↔ k.roof = true := by
  simp only [flag,fstP,app₁,Dot.code,eval_leftCode,eval_rightCode,unpair_pair,boolOK]

def payload := pair k.code (pair t.code (pair v.code (pair j z)))
def inputs := three p.code b.code (payload k t v j z)

def past : Program 3 := .proj 0
def now : Program 3 := .proj 1
def key := fstP arg
def marker := fstP (sndP arg)
def pivot := fstP (sndP (sndP arg))
def slot := fstP (sndP (sndP (sndP arg)))
def target := sndP (sndP (sndP (sndP arg)))
def offset := count.apply₁ past

def bridgeCode (n : Nat) : Program 3 :=
  let l := (level n).apply₂ now target
  toSlot.apply₂ ((region n).apply₂ past l) ((shift n).apply₂ target offset)

theorem bridgeOK :
    (bridgeCode n).eval (inputs p b k t v j z) = Diagram.edges (bridges n p b z) := by
  simp only [bridgeCode,target,offset,past,now,arg,sndP,inputs,payload,app₁,app₂,project,
    first₃,second₃,last₃,eval_rightCode,unpair_pair,countOK,levelOK,regionOK,shiftOK,toSlotOK]
  rfl

def relations (n : Nat) (read : Program 1) :=
  Lists.append.apply₂ (read.apply₁ past) ((shifted n true).apply₂ (read.apply₁ now) offset)

theorem relationsOK (read : Program 1) (get : Board → Dots.Edges)
    (ok : ∀ a : Board, read.eval (Fin.cases a.code Fin.elim0) = Diagram.edges (get a)) :
    (relations n read).eval (inputs p b k t v j z) =
      Diagram.edges (get p ++ edgesAt n p.dots.length (get b)) := by
  simp only [relations,inputs,past,now,offset,app₁,app₂,project,first₃,second₃,countOK,ok,bothOK]
  exact Lists.eval_append _ _ _

def arrowsCode (n : Nat) := Lists.append.apply₂ (relations n down) (bridgeCode n)

theorem arrowsOK : (arrowsCode n).eval (inputs p b k t v j z) =
    Diagram.edges (p.graph.down ++ edgesAt n p.dots.length b.graph.down ++ bridges n p b z) := by
  rw [arrowsCode,app₂,bridgeOK,relationsOK _ _ _ _ _ _ _ _ down (fun a => a.graph.down) downOK]
  exact Lists.eval_append _ _ _

end Trip

end Machine
end TimeTravelZF.Inaccessible
