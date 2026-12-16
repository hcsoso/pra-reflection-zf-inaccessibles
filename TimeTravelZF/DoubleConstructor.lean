import TimeTravelZF.DoubleFrames

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def fromDouble {q : Program 3} (path : Includes doubleRule q) (k p d g t a b : Term n)
    (scope : Proof Δ (inScope d g))
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 9) (atFrame k p d g) t)))
    (ok : Proof Δ (inputOK (structural q) (.binary (checkerBranches 9) (atFrame k p d g) t) a b)) :
    Proof Δ (provesAt q (addressFormula 9 p g (hd a) (hd (tl a))) (translated g)) := by
  have facts := doubleFacts k p d g t live
  have frames : Proof Δ (checked (guarded (structural q)) (doubleStack p d g t) a b) :=
    (mapThree (check (guarded (structural q))) (Proof.conjRight facts).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have first := Script.Scan.pop (guarded (structural q)) frames
  have mem := Proof.conjLeft facts
  have pos := liveEq (negScope d (firstParam p))
    (liveEq (negScope d (negCode (firstParam p))) (memberScope scope mem))
  have left := readRow (scopeCons pos scope) first.row
  have target := memTransport (.refl _) (renderTwice (firstParam p)).symmEq (translateMember mem)
  have context := imageCons (Δ := Δ) (Source.render ZF.Bisimulation.templates) (firstParam p) g
  exact transport (sourceUnaryEq 5 (firstParam p) g (hd a)) (.refl _)
    (doubleIntro path target (transport (.refl _) context.symmEq left))

def doubleConstructor {q : Program 3} (path : Includes doubleRule q) (make : Program 3) :
    Constructor 9 make (structural q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    exact (structuralEq q (.binary .nodeCode (.numeral 9) p) d g _ _).eqTrans
      (fromDouble path (.numeral 9) p d g t a b scope live ok)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
