import TimeTravelZF.SourceGuard

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan ZF.Bisimulation

def structural (q : Program 3) : Program 3 :=
  let g := rightCode.apply₁ (rightCode.apply₁ (.proj 0 : Program 3))
  (checkAt q).apply₂ (.proj 1) ((Source.ctx templates).apply₁ g)

def structuralEq (q : Program 3) (s d g a b : Term n) :
    Proof Δ (.eq (.ternary (structural q) (frame s d g) a b)
      (.binary (checkAt q) a (translated g))) := by
  let xs := input (frame s d g) a b
  have i : Proof Δ (.eq (.app (.proj 0) xs) (frame s d g)) := .equation (.proj 0 xs)
  have fields := (unaryComp .rightCode _ xs i).eqTrans (pairFields.right _ _)
  have gamma := (unaryComp .rightCode _ xs fields).eqTrans (pairFields.right _ _)
  exact binaryComp (checkAt q) (.proj 1) _ xs (.equation (.proj 1 xs))
    (unaryComp (Source.ctx templates) _ xs gamma)

def fromClash {q : Program 3} (path : Includes clashRule q) {p g : Term n}
    (h : Proof Δ (sourcePremises p g)) :
    Proof Δ (provesAt q (.binary (Source.clash templates) p g) (translated g)) :=
  transport (sourceClashEq p g) (.refl _) (clash path (translateMember (.conjLeft h))
    (memTransport (.refl _) (renderNeg p).symmEq (translateMember (.conjRight h))))

def clashConstructor {q : Program 3} (path : Includes clashRule q) (make : Program 3) :
    Constructor 0 make (structural q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    exact (structuralEq q (.binary .nodeCode (.numeral 0) p) d g _ _).eqTrans
      (fromClash path (clashBranch (.numeral 0) p d g t live))

def cutContexts {q : Program 3} (path : Includes cutRule q) {a g l r : Term n}
    (left : Proof Δ (provesAt q l (translated (push a g))))
    (right : Proof Δ (provesAt q r (translated (push (negCode a) g)))) :
    Proof Δ (provesAt q (cutCell (rendered a) (translated g) l r) (translated g)) := by
  have pos := imageCons (Δ := Δ) (Source.render templates) a g
  have neg := (imageCons (Δ := Δ) (Source.render templates) (negCode a) g).eqTrans
    (mapTwo .nodeCode (renderNeg a) (.refl _))
  exact cut path (transport (.refl _) pos.symmEq left) (transport (.refl _) neg.symmEq right)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
