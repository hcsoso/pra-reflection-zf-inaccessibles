import TimeTravelZF.BoundaryTheoryStack
import TimeTravelZF.TripAgreementWidthReplacement
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement ZF.ScriptStack
variable {n : Nat} {Δ : List (Formula n)} {p a g t b : Term n}

def scope (k : Nat) : Proof Δ (inScope .zero (context k)) := by
  cases k with
  | zero => exact nilScope _
  | succ k =>
    have sc : ZF.Formula.Scoped 0 (.ex (ZF.Boundary.tower k)) :=
      ZF.Boundary.scoped_assumptions (k+1) _ (List.mem_singleton_self _)
    exact scopeCons (WidthScan.Compiler.quotedScope _ sc (withinOf (zeroAdd .zero))) (nilScope _)

def scopeDenial (k : Nat) (h : Proof Δ (.eq (.binary (check k) p a) .one)) :
    Proof Δ (inScope .zero (initialDenial k a)) :=
  scopeCons (liveEq (negScope .zero a).symmEq (.conjLeft (conclusionEnd k p a h))) (scope k)

def headAt (f : Program 2) (p g : Term n) :=
  hd (Certification.assembled f rules p (firstState p g))

def row {f w : Program 2} {test : Program 3} (r : Local f w test)
    (ok : Proof Δ (.eq (.binary (scriptRun rules) p (firstState p g)) .one))
    (sc : Proof Δ (inScope .zero g)) :
    Proof Δ (.eq (.ternary test (frame p .zero g) (headAt f p g) (headAt w p g)) .one) := by
  have allRows := (cert f w test).certifiedAssembly (localRules r) p _ ok
  have top := Proof.conjRight (Proof.conjRight (singleton (guarded test)
    (x := frame p .zero g) allRows))
  exact guardElim test sc top

def address (p g : Term n) := lowered (headAt Source.sourceBuilder p g)

def certified (x ctx : Term n) :=
  Formula.conj (provesAt Replace.scanner x ctx) (WidthScan.valid x .zero)

/-- Read the normalization and the width bound from the same certified row. -/
def fromStack (ok : Proof Δ (.eq (.binary (scriptRun rules) p (firstState p g)) .one))
    (sc : Proof Δ (inScope .zero g)) :
    Proof Δ (certified (address p g) (translated g)) := by
  have h := row (translationLocal (allConstructors (make := fun _ => .zero 3)
    (fun j lt => WidthScan.Compiler.constructorAt lt
      (WidthScan.Compiler.verifiedBases.allRows j lt)))) ok sc
  have r := (WidthScan.Compiler.testAt p .zero g _ _).elim h
  exact .conjIntro ((normalizedEq Replace.scanner p .zero g _ _).symmEq.eqTrans (.conjLeft r))
    (.conjRight r)

def move (idx : Proof Δ (.eq a p)) (ctx : Proof Δ (.eq g t))
    (h : Proof Δ (certified p t)) : Proof Δ (certified a g) :=
  .conjIntro (transport idx ctx (.conjLeft h))
    (WidthScan.change idx.symmEq (.refl _) (.conjRight h))

def deniedTranslation (k : Nat) (a : Term n) :
    Proof Δ (.eq (translated (initialDenial k a)) (deniedCtx (rendered a) (translated (context k)))) :=
  (imageCons (Source.render ZF.Bisimulation.templates) (negCode a) (context k)).eqTrans
    (mapTwo .nodeCode (renderNeg a) (.refl _))

def contradiction (k : Nat) (h : Proof Δ (.eq (.unary (refute k) p) .one)) :
    Proof Δ (certified (address p (context k)) (translated (context k))) :=
  fromStack (contradictionEnd k p h) (scope k)

def conclusion (k : Nat) (h : Proof Δ (.eq (.binary (check k) p a) .one)) :
    Proof Δ (certified (address p (initialDenial k a))
      (deniedCtx (rendered a) (translated (context k)))) :=
  move (.refl _) (deniedTranslation k a).symmEq
    (fromStack (.conjRight (conclusionEnd k p a h)) (scopeDenial k h))
end TimeTravelZF.Inaccessible.Theory.Compile
