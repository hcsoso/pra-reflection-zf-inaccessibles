import TimeTravelZF.TripAgreementTripleSourceCut
import TimeTravelZF.TripAgreementWidthRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler
open ObjectWalk.DiagonalRead (accepts)

def render (h : Proof Δ (fitsAt d a)) : Proof Δ (accepts d (rendered a)) :=
  ObjectWalk.DiagonalRead.compile (Track.Batch.renderedPresentation h (.refl _))

def clashRow : Row 0 := by
  intro m Γ p d g t a b x s _ _ _
  have out := (mapOne lowerCode (sourceClashEq (Δ := Γ) p g)).eqTrans (lowerLeaf _ _)
  exact change out.symmEq (.refl _) (terminal (j := 0) _ _ _ _ _ _
    (by decide) (by decide) (by decide) (by decide) (by decide))

def cutRow : Row 10 := by
  intro m Γ p d g t a b x s scope live ok
  have facts := cutFacts (.numeral 10) p d g t live
  have frames : Proof Γ (checked (guarded test) (cutStack p d g t) a b) :=
    (mapThree (check (guarded test)) (Proof.conjRight facts).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have first := Script.Scan.pop (guarded test) frames
  have second := Script.Scan.pop (guarded test) first.rest
  have pos := liveEq (Proof.conjLeft facts).symmEq (.succNotZero .zero)
  have neg := liveEq (negScope d (firstParam p)).symmEq pos
  have left := read (scopeCons pos scope) first.row
  have right := read (scopeCons neg scope) second.row
  have out := (mapOne lowerCode (sourceCutEq (Δ := Γ) p g (hd a) (hd (tl a)))).eqTrans
    (lowerCut _ _ _ _)
  exact change out.symmEq (.refl _) (cut (render pos) left right)

def doubleRow : Row 9 := by
  intro m Γ p d g t a b x s scope live ok
  have facts := doubleFacts (.numeral 9) p d g t live
  have frames : Proof Γ (checked (guarded test) (doubleStack p d g t) a b) :=
    (mapThree (check (guarded test)) (Proof.conjRight facts).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have first := Script.Scan.pop (guarded test) frames
  have mem := Proof.conjLeft facts
  have pos := liveEq (negScope d (firstParam p))
    (liveEq (negScope d (negCode (firstParam p))) (memberScope scope mem))
  have left := read (scopeCons pos scope) first.row
  have out := (mapOne lowerCode (sourceUnaryEq (Δ := Γ) 5 (firstParam p) g (hd a))).eqTrans
    (lowerNeg _ _ _)
  exact change out.symmEq (.refl _) (cut (render pos) left
    (terminal (j := 0) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)))

def unpackRow : Row 5 := by
  intro m Γ p d g t a b x s scope live ok
  have facts := unpackFacts (.numeral 5) p d g t live
  have frames : Proof Γ (checked (guarded test) (unpackStack p d g t) a b) :=
    (mapThree (check (guarded test)) (Proof.conjRight facts).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have first := Script.Scan.pop (guarded test) frames
  have mem := Proof.conjLeft facts
  have parts := joinScope (memberScope scope mem)
  have child := read (scopeCons (.conjLeft parts) (scopeCons (.conjRight parts) scope))
    first.row
  have out := (mapOne lowerCode (sourceBinaryEq (Δ := Γ) 1 3 (firstParam p) (leftScript p)
    g (hd a) .zero)).eqTrans (TreeScan.lowerPass 3 (by decide) _ _ _)
  exact change out.symmEq (.refl _) (unpack child)

def splitRow : Row 6 := by
  intro m Γ p d g t a b x s scope live ok
  have facts := splitBranchFacts (.numeral 6) p d g t live
  have frames : Proof Γ (checked (guarded test) (splitStack p d g t) a b) :=
    (mapThree (check (guarded test)) (Proof.conjRight facts).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have first := Script.Scan.pop (guarded test) frames
  have second := Script.Scan.pop (guarded test) first.rest
  have mem := Proof.conjLeft facts
  have parts := joinScope (a := firstParam p) (b := leftScript p)
    (liveEq (negScope d _) (memberScope scope mem))
  have u := liveEq (negScope d (firstParam p)).symmEq (Proof.conjLeft parts)
  have v := liveEq (negScope d (leftScript p)).symmEq (Proof.conjRight parts)
  have left := read (scopeCons u scope) first.row
  have right := read (scopeCons v scope) second.row
  have out := (mapOne lowerCode (sourceBinaryEq (Δ := Γ) 2 4 (firstParam p) (leftScript p)
    g (hd a) (hd (tl a)))).eqTrans (lowerSplitEq _ _ _ _ _)
  exact change out.symmEq (.refl _) (cut (render (.conjLeft parts))
    (cut (render (.conjRight parts))
      (terminal (j := 4) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
      (keep right)) left)

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
