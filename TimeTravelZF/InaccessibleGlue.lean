import TimeTravelZF.InaccessibleBridge
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}
namespace Trip
open Diagram
variable (n : Nat) (p b : Board) (k t v : Dot) (j z : Nat)

def paramCode (n : Nat) :=
  let ph := history.apply₁ pivot
  let kh := history.apply₁ key
  Lists.zipEdges.apply₂ ph ((slots n).apply₂ kh offset)

theorem paramOK : (paramCode n).eval (inputs p b k t v j z) =
    Diagram.edges (v.hist.zip (k.hist.map (right n p.dots.length))) := by
  simp only [paramCode,inputs,payload,key,pivot,fstP,sndP,offset,past,arg,app₁,app₂,project,
    first₃,last₃,eval_leftCode,eval_rightCode,unpair_pair,histOK,countOK,slotsOK,Lists.eval_zipEdges,
    Diagram.edges]

def lowerTest : Program 2 :=
  let i := fstP (.proj 0 : Program 2)
  let d := fstP (.proj 1 : Program 2)
  let j := sndP (.proj 1 : Program 2)
  Lists.member.apply₂ d (pairCode.apply₂ i j)

theorem lowerTestOK (e : Nat × Nat) :
    lowerTest.eval (two (edgeCode e) (pair (Diagram.edges p.graph.down) j)) = 1 ↔
      p.below e.1 j = true := by
  simp only [lowerTest,fstP,sndP,app₁,app₂,project,first₂,last₂,eval_leftCode,
    eval_rightCode,edgeCode,unpair_pair,eval_pairCode]
  exact edgeTest p e.1 j

def lowerList (p : Board) (n j : Nat) (t : Dot) :=
  ((List.range (p.width n)).zip t.hist).filter (fun e => p.below e.1 j)

def lowerCode (n : Nat) :=
  let xs := Lists.indices.apply₁ ((width n).apply₁ past)
  let es := Lists.zipEdges.apply₂ xs (history.apply₁ marker)
  let filter := pairCode.apply₂ (down.apply₁ past) slot
  (shifted n false).apply₂ ((Lists.selectBy lowerTest).apply₂ es filter) offset

theorem lowerOK : (lowerCode n).eval (inputs p b k t v j z) =
    Diagram.edges ((lowerList p n j t).map (fun (i,y) => (i,right n p.dots.length y))) := by
  simp only [lowerCode,inputs,payload,past,arg,slot,marker,offset,fstP,sndP,app₁,app₂,
    project,first₃,last₃,eval_leftCode,eval_rightCode,unpair_pair,widthOK,Lists.eval_indices,
    histOK,Lists.eval_zipEdges,downOK,eval_pairCode,countOK]
  rw [Lists.eval_selectBy lowerTest edgeCode _ (fun e => p.below e.1 j) (lowerTestOK p j)]
  exact secondOK n _ _

def glueCode (n : Nat) :=
  let a := Lists.append.apply₂ (relations n same) (paramCode n)
  Lists.append.apply₂ a (lowerCode n)

theorem glueOK : (glueCode n).eval (inputs p b k t v j z) =
    Diagram.edges (glue n p b k t v j) := by
  simp only [glueCode,app₂,paramOK,lowerOK,
    relationsOK n p b k t v j z same (fun a => a.graph.same) sameOK]
  simp only [Diagram.edges,Lists.eval_append]
  rfl

end Trip

end Machine
end TimeTravelZF.Inaccessible
