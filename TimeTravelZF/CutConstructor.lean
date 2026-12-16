import TimeTravelZF.CutFrames

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def readRow {q : Program 3} {s d g a b : Term n} (scope : Proof Δ (inScope d g))
    (row : Proof Δ (.eq (.ternary (guarded (structural q)) (frame s d g) a b) .one)) :
    Proof Δ (provesAt q a (translated g)) :=
  (structuralEq q s d g a b).symmEq.eqTrans (guardElim _ scope row)

def fromCut {q : Program 3} (path : Includes cutRule q) (k p d g t a b : Term n)
    (scope : Proof Δ (inScope d g))
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 10) (atFrame k p d g) t)))
    (ok : Proof Δ (inputOK (structural q) (.binary (checkerBranches 10) (atFrame k p d g) t) a b)) :
    Proof Δ (provesAt q (addressFormula 10 p g (hd a) (hd (tl a))) (translated g)) := by
  have facts := cutFacts k p d g t live
  have frames : Proof Δ (checked (guarded (structural q)) (cutStack p d g t) a b) :=
    (mapThree (check (guarded (structural q))) (Proof.conjRight facts).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have first := Script.Scan.pop (guarded (structural q)) frames
  have second := Script.Scan.pop (guarded (structural q)) first.rest
  have pos := liveEq (Proof.conjLeft facts).symmEq (.succNotZero .zero)
  have neg := liveEq (negScope d (firstParam p)).symmEq pos
  have left := readRow (scopeCons pos scope) first.row
  have right := readRow (scopeCons neg scope) second.row
  exact transport (sourceCutEq p g _ _) (.refl _) (cutContexts path left right)

def cutConstructor {q : Program 3} (path : Includes cutRule q) (make : Program 3) :
    Constructor 10 make (structural q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    exact (structuralEq q (.binary .nodeCode (.numeral 10) p) d g _ _).eqTrans
      (fromCut path (.numeral 10) p d g t a b scope live ok)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
