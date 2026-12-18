import TimeTravelZF.BoundaryPasteEdges
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Paste
open Travel View Journey
variable {z d u v w m r l g : Term n}

open Travel.Anchor
def raiseLaw : Law where
  claim g d _ := .eq (cat (raised g) (raised d)) (raised (cat g d))
  free _ _ _ := .eq _ _
  subst := by
    intros
    simp only [raised,mapped,cat,Formula.subst,Term.subst_binary,Term.subst_zero]

def raiseRules : raiseLaw.Rules where
  nil := by
    intro n Γ d _
    exact (mapTwo Lists.append (mappedNil liftDot .zero) (.refl (raised d))).eqTrans
      ((catNil _).eqTrans (mapTwo (Lists.transform liftDot) (catNil d).symmEq (.refl _)))
  cons := by
    intro n Γ x g d _ ih
    have l := (mapTwo Lists.append (mappedCons (Δ := Γ) liftDot x g .zero)
      (.refl (raised d))).eqTrans (catCons _ _ _)
    have q := (mapTwo (Lists.transform liftDot) (catCons (Δ := Γ) x g d)
      (.refl .zero)).eqTrans (mappedCons _ _ _ _)
    exact l.eqTrans ((mapTwo .nodeCode (.refl _) ih).eqTrans q.symmEq)

namespace InputsAt
variable {ys : Fin 3 → Term n} (h : InputsAt Δ ys s m r a d u v j z)
include h

def dotList (pos : Proof Δ (nonzeroTerm (credit a))) :
    Proof Δ (.eq (.app (Machine.Trip.pasteDots 0) ys) (raised (Travel.pasted s u a))) := by
  have amount := (unaryComp Machine.Trip.credit _ ys (firstField h.arg)).eqTrans (creditEq _)
  have bounds := binaryComp .pairCode _ _ ys h.offset
    ((unaryComp .pred _ ys amount).eqTrans (predSucc _))
  have moved := (binaryComp (Machine.Trip.copies 0) _ _ ys (firstField h.now) bounds).eqTrans
    (copies _ _ pos)
  exact (binaryComp Lists.append _ _ ys (firstField h.past) moved).eqTrans
    (raiseLaw.prove raiseRules _ _ .zero)

def joined (pos : Proof Δ (nonzeroTerm (credit a))) :
    Proof Δ (.eq (.app (Machine.Trip.join (Machine.Trip.pasteDots 0)
      (Machine.Trip.relations 0 Machine.Trip.readMarks)) ys)
      (Target.body (raised (Travel.pasted s u a)) (fst (snd u))
        (Coverage.marksAfter (fst u) r m) (snd (snd u)))) := by
  have prior := secondField h.past
  have control := secondField (secondField prior)
  have marks := h.relations Machine.Trip.readMarks (markList _ _) (markList _ _)
  exact binaryComp .pairCode _ _ ys (h.dotList pos) (binaryComp .pairCode _ _ ys
    (firstField prior) (binaryComp .pairCode _ _ ys marks control))

end InputsAt

def diagramAfter (s a d u v j z : Term n) :=
  Grid.sat (plus (width u) (count s)) (Agreement.raw s a d u v j) (combined s u z)

def source (s a d u v j z : Term n) :
    Proof Δ (.eq (Coverage.oldBody s a d u v j z)
      (pair (Travel.pasted s u a) (pair (diagramAfter s a d u v j z) (snd (snd u))))) := by
  let ys := input u (snd s) (fields a d v j z)
  have old : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have cur : Proof Δ (.eq (.app (.proj 1) ys) (snd s)) := .equation (.proj 1 ys)
  have f : Proof Δ (.eq (.app (.proj 2) ys) (fields a d v j z)) := .equation (.proj 2 ys)
  have len := binaryComp .add _ _ ys
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys old))
    (unaryComp Lists.size _ ys (unaryComp .leftCode _ ys cur))
  have ds := (ternaryComp pasteDots _ _ _ ys old cur (credential (firstField f))).eqTrans
    (dotsEq u s a)
  have graphEq := ternaryComp Diagram.saturate _ Agreement.pasteLinks Trip.arrows ys len
    (Agreement.rawEq s a d u v j z) (combinedEq s a d u v j z)
  exact binaryComp .pairCode _ _ ys ds (binaryComp .pairCode _ _ ys graphEq
    (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys old)))
end Paste

end TimeTravelZF.Inaccessible.Deduction.Sequence
