import TimeTravelZF.TripAgreementProofTreeDepthWalk
import TimeTravelZF.TripAgreementWidthLogical

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler
open ObjectWalk
open ObjectWalk.DiagonalRead (accepts ones getMark)

def quotedForm {o : Nat} (A : F) (fit : A.obj ≤ o) (bound : Proof Δ (Internal.lower d (.numeral o))) :
    Proof Δ (accepts d (Library.Encode.val (Source.Quote.form A))) := by
  refine DiagonalRead.write (ProofTree.Depth.walk
    (ProofTree.Depth.beginSlots _ Joint.probe (ones d) ?_) A fit (withinSelf _))
  intro j hj
  have e := (getMark (extendBound bound (Raise.numeralLe (j+1) o hj))).symmEq
  exact Occurrence.transport e e Joint.probeOne

def banks (d : Term n) : Proof Δ (accepts d Fresh.banks) := by
  have h := quotedForm (Δ := Δ) (o := 0) (.ex (.bank 0)) (by decide) (fitOfGap (zeroAdd d))
  have e := Library.Encode.tag (Δ := Δ) 10 (Library.Encode.tag 4 Library.Encode.zero)
  exact (mapTwo DiagonalRead.widthTest (.refl d) e.symmEq).eqTrans h

def freshRow : Row 4 := by
  intro m Γ p d g t a b x s scope live ok
  have h := freshInput (q := Replace.scanner) (.numeral 4) p d g t a b scope
    (Projection.inputs project live ok)
  have frames : Proof Γ (Script.Scan.checked (guarded test)
      (push (frame p (.unary .succ d) (lifted g)) t) a b) :=
    (mapThree (Script.Scan.check (guarded test)) (freshFacts (.numeral 4) p d g t).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have child := read (liftScope scope) (Script.Scan.pop _ frames).row
  have eq := Fresh.lowerFresh (g := translated g) (l := hd a) (Proof.conjLeft (TreeScan.recover h))
  exact change eq.symmEq (.refl _) (cut (banks d) (witness (keep child))
    (terminal (j := 21) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)))

def witnessRow : Row 7 := by
  intro m Γ p d g t a b x s scope live ok
  have facts := witnessFacts (.numeral 7) p d g t live
  have frames : Proof Γ (Script.Scan.checked (guarded test) (witnessStack p d g t) a b) :=
    (mapThree (Script.Scan.check (guarded test)) (Proof.conjRight facts).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have body := existsScope (d := d) (a := firstParam p) (memberScope scope (Proof.conjLeft facts))
  have child := read (scopeCons body (liftScope scope)) (Script.Scan.pop _ frames).row
  have out := (mapOne lowerCode (sourceUnaryEq (Δ := Γ) 6 (firstParam p) g (hd a))).eqTrans
    (lowerWitness _ _ _)
  exact change out.symmEq (.refl _) (witness child)

def instanceRow : Row 8 := by
  intro m Γ p d g t a b x s sc live ok
  have h := Inst.inputs (q := Replace.scanner) (.numeral 8) p d g t a b sc live
    (Projection.inputs project live ok)
  have facts := Inst.facts (.numeral 8) p d g t live
  have frames : Proof Γ (Script.Scan.checked (guarded test) (Inst.stack p d g t) a b) :=
    (mapThree (Script.Scan.check (guarded test)) (Proof.conjRight (Proof.conjRight facts)).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have body := existsScope (d := d) (a := firstParam p)
    (liveEq (negScope d _) (memberScope sc (Proof.conjLeft (Proof.conjRight facts))))
  have lt := Proof.conjLeft facts
  have sub := Inst.scope body lt
  have child := read (scopeCons (liveEq (negScope d _).symmEq sub) sc) (Script.Scan.pop _ frames).row
  have out := (mapOne lowerCode (Inst.sourceEq (Δ := Γ) (firstParam p) (leftScript p)
    g (hd a))).eqTrans (Inst.lowerInstance (l := hd a) (Proof.conjLeft (TreeScan.recover (.conjRight h))))
  have eq := Commute.renameFormula instantiateIndex (leftScript p) body
  have acceptedSub := (mapTwo DiagonalRead.widthTest (.refl d) eq.symmEq).eqTrans (render sub)
  exact change out.symmEq (.refl _) (cut acceptedSub
    (instanceAt (replaceBound (.refl _) (mapOne .succ (pairFields.right _ _).symmEq) lt)) child)

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
