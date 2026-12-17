import TimeTravelZF.InaccessibleDispatch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

namespace Trip

def shift (n : Nat) : Program 2 :=
  let i : Program 2 := .proj 0
  ifLt i (constNat 2 n) i (Program.add.apply₂ (.proj 1) i)

theorem shiftOK (n i k : Nat) : (shift n).eval (two i k) = right n k i := by
  simp only [shift,eval_ifLt,app₂,project,first₂,last₂,eval_constNat,eval_add,right]

def slots (n : Nat) := Lists.transform (shift n)

theorem slotsOK (n : Nat) (l : List Nat) (k : Nat) :
    (slots n).eval (two (listCode id l) k) = listCode id (l.map (right n k)) :=
  Lists.eval_transform (shift n) id id (right n k) k (fun i => shiftOK n i k) l

def edge (n : Nat) (both : Bool) : Program 2 :=
  let v := leftCode.apply₁ (.proj 0 : Program 2)
  let w := rightCode.apply₁ (.proj 0 : Program 2)
  pairCode.apply₂ (if both then (shift n).apply₂ v (.proj 1) else v)
    ((shift n).apply₂ w (.proj 1))

def mapEdge (n k : Nat) (both : Bool) (e : Nat × Nat) :=
  (if both then right n k e.1 else e.1,right n k e.2)

theorem edgeOK (n k : Nat) (both : Bool) (e : Nat × Nat) :
    (edge n both).eval (two (edgeCode e) k) = edgeCode (mapEdge n k both e) := by
  cases both <;> simp only [edge,mapEdge,edgeCode,Bool.false_eq_true,↓reduceIte,
    app₂,app₁,project,first₂,last₂,eval_leftCode,eval_rightCode,unpair_pair,shiftOK,eval_pairCode]

def shifted (n : Nat) (both : Bool) := Lists.transform (edge n both)

theorem bothOK (n k : Nat) (es : Dots.Edges) :
    (shifted n true).eval (two (Diagram.edges es) k) = Diagram.edges (edgesAt n k es) :=
  Lists.eval_transform (edge n true) edgeCode edgeCode (mapEdge n k true) k (edgeOK n k true) es

theorem secondOK (n k : Nat) (es : Dots.Edges) :
    (shifted n false).eval (two (Diagram.edges es) k) =
      Diagram.edges (es.map fun (i,v) => (i,right n k v)) :=
  Lists.eval_transform (edge n false) edgeCode edgeCode (mapEdge n k false) k (edgeOK n k false) es

def carry (n : Nat) : Program 2 :=
  let d : Program 2 := .proj 0
  let p : Program 2 := .proj 1
  let rest := rightCode.apply₁ d
  let tail := rightCode.apply₁ rest
  let info := rightCode.apply₁ tail
  let credit := leftCode.apply₁ info
  let cap := rightCode.apply₁ p
  let hist := (slots n).apply₂ (rightCode.apply₁ info) (leftCode.apply₁ p)
  let extra := pairCode.apply₂ (ifLt credit cap credit cap) hist
  pairCode.apply₂ (leftCode.apply₁ d) (pairCode.apply₂ (leftCode.apply₁ rest)
    (pairCode.apply₂ (leftCode.apply₁ tail) extra))

theorem carryOK (n k cap : Nat) (d : Dot) :
    (carry n).eval (two d.code (pair k cap)) = (d.carry n k cap).code := by
  have bound : (if d.credit < cap then d.credit else cap) = min d.credit cap := by
    split <;> omega
  simp only [carry,app₂,app₁,project,first₂,last₂,Dot.code,Dot.carry,eval_leftCode,
    eval_rightCode,unpair_pair,eval_ifLt,bound,slotsOK,eval_pairCode]

def copies (n : Nat) := Lists.transform (carry n)

theorem copiesOK (n k cap : Nat) (ds : List Dot) :
    (copies n).eval (two (listCode Dot.code ds) (pair k cap)) =
      listCode Dot.code (ds.map (Dot.carry n k cap)) :=
  Lists.eval_transform (carry n) Dot.code Dot.code (Dot.carry n k cap) (pair k cap) (carryOK n k cap) ds

end Trip

end Machine
end TimeTravelZF.Inaccessible
