import TimeTravelZF.BoundaryPasteDots
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Paste
open Travel View Journey
variable {z d u v w m r l g : Term n}

open Travel.Anchor

def total (s u a : Term n) :
    Proof Δ (.eq (Travel.size (raised (Travel.pasted s u a))) (plus (width u) (count s))) := by
  have len := Proof.conjLeft ((Anchor.sizeLaw carryDot).prove (Δ := Δ)
    (Anchor.sizeRules _) (fst u) (carriedList s u a) .zero)
  exact (mappedSize _ _ _).eqTrans (len.eqTrans
    (mapTwo .add (.refl _) (mappedSize carryDot (dots s) (pair (width u) (cap a)))))

def target {ys : Fin 3 → Term n} (h : InputsAt Δ ys s m r a d u v j z)
    (pos : Proof Δ (nonzeroTerm (credit a))) :
    Proof Δ (.eq (.app (Machine.Trip.pasteCode 0) ys)
      (Target.body (raised (Travel.pasted s u a)) (diagramAfter s a d u v j z)
        (Coverage.marksAfter (fst u) r m) (snd (snd u)))) := by
  have e := ternaryComp (Machine.closeBoard 0) _ _ _ ys (h.joined pos) h.glue h.arrows
  have last := Target.closeBoard (flatRaised (Δ := Δ) (Travel.pasted s u a)) (fst (snd u))
    (pair (Coverage.marksAfter (fst u) r m) (snd (snd u)))
    (Agreement.raw s a d u v j) (combined s u z)
  exact e.eqTrans (last.eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapThree Diagram.saturate (total s u a) (.refl _) (.refl _)) (.refl _))))

def paneOf (e : Proof Δ (.eq x (pair d (pair g k)))) (m : Term n) :
    Proof Δ (.eq (pane x m) (Target.body (raised d) g m k)) := by
  have ds := (mapOne .leftCode e).eqTrans (pairFields.left _ _)
  have rest := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  have gs := (mapOne .leftCode rest).eqTrans (pairFields.left _ _)
  have ctl := (mapOne .rightCode rest).eqTrans (pairFields.right _ _)
  exact mapTwo .pairCode (mapTwo (Lists.transform liftDot) ds (.refl _))
    (mapTwo .pairCode gs (mapTwo .pairCode (.refl _) ctl))

def equation : Coverage.pasteEquation := by
  intro n Δ s p m a d u v j z pos
  let r := pageMarks p (Travel.stamp d)
  let ys := input (pane u r) (pane (snd s) m)
    (fields (Journey.lifted a) (Journey.lifted d) (Journey.lifted v) j z)
  have h : InputsAt Δ ys s m r a d u v j z :=
    ⟨.equation (.proj 0 ys),.equation (.proj 1 ys),.equation (.proj 2 ys)⟩
  exact (target h pos).eqTrans
    (paneOf (source s a d u v j z) (Coverage.newMarks p m d u)).symmEq

def simulation : systems.Local (Ticks.joint Coverage.check) :=
  Coverage.localOfEquation equation
end Paste

end TimeTravelZF.Inaccessible.Deduction.Sequence
