import TimeTravelZF.BoundaryEdgeGrid
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

namespace Target
open Script.Scan TreeScan TreeScan.Travel.Inputs.Archive
variable {d r x y j : Term n}

namespace Small
open Travel.Grid
open Source (cell)

variable {g : Edges} {u v : Bool}

def stepB (w k : Bool) (g : Edges) := select w (bridgeB g k)
def closeB (w : Bool) (g : Edges) :=
  if w then stepB w true (stepB w false g) else stepB w false g

def advanceEq (w k : Bool) (g : Edges)
    (h : Proof Δ (.eq (stages (count w) t (bit k)) (code g))) :
    Proof Δ (.eq (stages (count w) t (.unary .succ (bit k))) (code (stepB w k g))) := by
  have args := mapTwo .pairCode (.refl (bit k)) h
  exact (Travel.Grid.advance _ _ _).eqTrans
    ((mapTwo (Diagram.select Travel.Grid.bridge) (.refl _) args).eqTrans
      (filterEq w _ _ _ (bridgeAt g k)))

def closed (w : Bool) (g : Edges) :
    Proof Δ (.eq (.binary Diagram.closeEdges (count w) (code g)) (code (closeB w g))) := by
  have first := advanceEq (Δ := Δ) w false g (Travel.Grid.start _ (code g))
  refine (Travel.Grid.closeEq _ _).eqTrans ?_
  cases w with
  | false => exact first
  | true => exact advanceEq true true _ first

def components (w : Bool) (g : Edges) := closeB w (select w (glueB g))
def downward (w : Bool) (q l : Edges) := closeB w (select w (fun i j => arrowsB q i j l))

def componentsEq (w : Bool) (g : Edges) :
    Proof Δ (.eq (eqPart (count w) (code g)) (code (components w g))) :=
  (mapTwo Diagram.closeEdges (.refl _) (filterEq w _ _ _ (glueAt g))).eqTrans (closed w _)

def saturation (w : Bool) (g l : Edges) :
    let q := components w g
    Proof Δ (.eq (sat (count w) (code g) (code l)) (pair (code q) (code (downward w q l)))) := by
  let xs : Fin 3 → Term n := Fin.cases (count w) (Fin.cases (code g) (Fin.cases (code l) Fin.elim0))
  have m : Proof Δ (.eq (.app (.proj 0) xs) (count w)) := .equation (.proj 0 xs)
  have e : Proof Δ (.eq (.app (.proj 1) xs) (code g)) := .equation (.proj 1 xs)
  have t : Proof Δ (.eq (.app (.proj 2) xs) (code l)) := .equation (.proj 2 xs)
  have eq := (binaryComp Diagram.closeEdges _ _ xs m
    (binaryComp (Diagram.select Travel.Grid.glue) _ _ xs m e)).eqTrans (componentsEq w g)
  have ar := (binaryComp (Diagram.select arrows) _ _ xs m (binaryComp .pairCode _ _ xs eq t)).eqTrans
    (filterEq w arrows (fun i j => arrowsB (components w g) i j l) _ (arrowsAt _ _))
  exact binaryComp .pairCode _ _ xs eq
    ((binaryComp Diagram.closeEdges _ _ xs m ar).eqTrans (closed w _))

def oneVertex : Proof Δ (.eq firstGraph Source.graph1) :=
  saturation false [] []

def twoVertices : Proof Δ (.eq secondGraph Source.graph2) := by
  have a := (mapOne .leftCode (oneVertex (Δ := Δ))).eqTrans (pairFields.left _ _)
  have b := (mapOne .rightCode (oneVertex (Δ := Δ))).eqTrans (pairFields.right _ _)
  have c := (mapTwo Lists.append b (.refl link01)).eqTrans (Travel.catNil _)
  exact (mapThree Diagram.saturate (.refl _) a c).eqTrans
    (saturation true [(false,false)] [(false,true)])
end Small
end Target

end TimeTravelZF.Inaccessible.Deduction
