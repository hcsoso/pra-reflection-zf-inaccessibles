import TimeTravelZF.InaccessiblePlan
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

def label (c : Bool) (p : Plan) := pair (boolCode c) (planCode p)
def continued := leftCode.apply₁ arg
def spec := rightCode.apply₁ arg
def height := leftCode.apply₁ spec
def isRoof := leftCode.apply₁ (rightCode.apply₁ spec)
def arrows := rightCode.apply₁ (rightCode.apply₁ spec)
def pages := leftCode.apply₁ (Program.proj (n := 3) 1)
def index (n : Nat) := (width n).apply₁ current

def fresh (n N : Nat) (s : State) (p : Plan) : Dot :=
  ⟨p.1,p.2.1,s.pages.length,N,List.range (s.now.width n)⟩

def freshCode (n : Nat) : Program 3 :=
  let hist := Lists.indices.apply₁ (index n)
  let credit := pairCode.apply₂ (.proj 0) hist
  let ticket := pairCode.apply₂ (Lists.size.apply₁ pages) credit
  pairCode.apply₂ height (pairCode.apply₂ isRoof ticket)

theorem freshOK (n N : Nat) (s : State) (c : Bool) (p : Plan) :
    (freshCode n).eval (three N s.code (label c p)) = (fresh n N s p).code := by
  simp only [freshCode,index,current,pages,height,spec,isRoof,arg,label,planCode,State.code,
    app₁,app₂,project,first₃,second₃,last₃,eval_leftCode,eval_rightCode,unpair_pair,widthOK,
    Lists.eval_indices,Lists.eval_size,eval_pairCode]
  rfl

def newMarks (n : Nat) (b : Board) (c : Bool) (p : Plan) : Dots.Edges :=
  let j := b.width n
  if c && p.2.1 && b.level n (j-1) == p.1 then [(j-1,j)] else []

def markTest (n : Nat) :=
  let last := pred.apply₁ (index n)
  andP (andP continued isRoof) (equalP ((level n).apply₂ current last) height)

theorem boolOK (b : Bool) : boolCode b = 1 ↔ b = true := by cases b <;> decide

theorem markTestOK (n N : Nat) (s : State) (c : Bool) (p : Plan) :
    (markTest n).eval (three N s.code (label c p)) = 1 ↔
      (c && p.2.1 && s.now.level n (s.now.width n - 1) == p.1) = true := by
  simp only [markTest,index,current,height,spec,continued,isRoof,arg,label,planCode,State.code,
    eval_andP,eval_equalP,app₁,app₂,project,second₃,last₃,eval_leftCode,eval_rightCode,
    unpair_pair,widthOK,eval_pred,levelOK,Bool.and_eq_true,beq_iff_eq,boolOK]

def markCode (n : Nat) :=
  let slot := index n
  let e := pairCode.apply₂ (pred.apply₁ slot) slot
  ifOne (markTest n) (nodeCode.apply₂ e (constNat 3 0)) (constNat 3 0)

theorem markOK (n N : Nat) (s : State) (c : Bool) (p : Plan) :
    (markCode n).eval (three N s.code (label c p)) = Diagram.edges (newMarks n s.now c p) := by
  simp only [markCode,eval_ifOne,markTestOK]
  simp only [index,current,State.code,app₁,app₂,project,second₃,
    eval_rightCode,unpair_pair,widthOK,eval_pred,eval_pairCode,eval_constNat,eval_nodeCode,newMarks]
  split <;> rfl

def enlarged (n N : Nat) (s : State) (c : Bool) (p : Plan) : Board :=
  {s.now with
    dots := s.now.dots ++ [fresh n N s p]
    marks := s.now.marks ++ newMarks n s.now c p}

def grow (d e : Program 3) :=
  let ds := Lists.append.apply₂ dots (nodeCode.apply₂ d (constNat 3 0))
  let ms := Lists.append.apply₂ marks e
  pairCode.apply₂ ds (pairCode.apply₂ graph (pairCode.apply₂ ms (rightCode.apply₁ rest)))

theorem growOK (d e : Program 3) (s : State) (N x : Nat) (v : Dot) (f : Dots.Edges)
    (hd : d.eval (three N s.code x) = v.code) (he : e.eval (three N s.code x) = Diagram.edges f) :
    (grow d e).eval (three N s.code x) =
      ({s.now with dots := s.now.dots ++ [v], marks := s.now.marks ++ f} : Board).code := by
  simp only [grow,marks,dots,graph,rest,current,app₁,app₂,hd,he,project,second₃,
    eval_constNat,eval_nodeCode,eval_pairCode]
  simp only [State.code,Board.code,eval_rightCode,eval_leftCode,unpair_pair,Diagram.edges,
    Lists.eval_append]
  rw [show node v.code 0 = listCode Dot.code [v] by rfl,Lists.eval_append]

def enlargeCode (n : Nat) := grow (freshCode n) (markCode n)

theorem enlargeOK (n N : Nat) (s : State) (c : Bool) (p : Plan) :
    (enlargeCode n).eval (three N s.code (label c p)) = (enlarged n N s c p).code :=
  growOK _ _ _ _ _ _ _ (freshOK n N s c p) (markOK n N s c p)

end Machine
end TimeTravelZF.Inaccessible
