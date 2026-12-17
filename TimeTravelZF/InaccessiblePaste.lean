import TimeTravelZF.InaccessibleGlue
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}
namespace Trip
open Diagram
variable (n : Nat) (p b : Board) (k t v : Dot) (j z : Nat)

def readMarks : Program 1 := fstP (sndP rightCode)

theorem marksOK : readMarks.eval (Fin.cases p.code Fin.elim0) = Diagram.edges p.marks := by
  simp only [readMarks,fstP,sndP,app₁,Board.code,eval_leftCode,eval_rightCode,unpair_pair,
    Diagram.edges]

def pasteDots (n : Nat) :=
  let bounds := pairCode.apply₂ offset (pred.apply₁ (credit.apply₁ key))
  Lists.append.apply₂ (fstP past) ((copies n).apply₂ (fstP now) bounds)

theorem pasteDotsOK : (pasteDots n).eval (inputs p b k t v j z) =
    listCode Dot.code (p.dots ++ b.dots.map (Dot.carry n p.dots.length (k.credit-1))) := by
  simp only [pasteDots,inputs,payload,past,now,offset,key,arg,fstP,app₁,app₂,project,
    first₃,second₃,last₃,eval_leftCode,unpair_pair,creditOK,countOK,eval_pred,eval_pairCode]
  simp only [Board.code,unpair_pair,copiesOK,Lists.eval_append]

def join (ds ms : Program 3) :=
  let prior := sndP past
  let ctl := sndP (sndP prior)
  pairCode.apply₂ ds (pairCode.apply₂ (fstP prior) (pairCode.apply₂ ms ctl))

theorem joinOK (ds ms : Program 3) (l : List Dot) (f : Dots.Edges)
    (hd : ds.eval (inputs p b k t v j z) = listCode Dot.code l)
    (hm : ms.eval (inputs p b k t v j z) = Diagram.edges f) :
    (join ds ms).eval (inputs p b k t v j z) = ({p with dots := l,marks := f} : Board).code := by
  simp only [join,fstP,sndP,app₁,app₂,hd,hm,eval_pairCode]
  simp only [inputs,past,project,first₃,Board.code,eval_rightCode,eval_leftCode,unpair_pair,
    Diagram.edges]

def combineBoard (close ds ms g a : Program 3) :=
  close.apply₃ (join ds ms) g a

def pasteCode (n : Nat) :=
  combineBoard (closeBoard n) (pasteDots n) (relations n readMarks) (glueCode n) (arrowsCode n)

theorem pasteOK : (pasteCode n).eval (inputs p b k t v j z) =
    (paste n p b k t v j z).code := by
  have joined := joinOK p b k t v j z _ _ _ _ (pasteDotsOK n p b k t v j z)
    (relationsOK n p b k t v j z readMarks Board.marks marksOK)
  rw [pasteCode,combineBoard,app₃,joined,glueOK,arrowsOK,closeOK]
  rfl

end Trip

end Machine
end TimeTravelZF.Inaccessible
