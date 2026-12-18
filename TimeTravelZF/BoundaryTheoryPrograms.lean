import TimeTravelZF.BoundaryTheoryRoot
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement ZF.ScriptStack
variable {n : Nat} {Δ : List (Formula n)} {p a g t b : Term n}

open Lowering
variable {m : Nat} {xs : Fin m → Term n} {f q : Program m}

/-- Replay the stack with its actual initial context. The last stack output
is lowered only after both premise addresses have been assembled. -/
def build (f q : Program m) : Program m :=
  let start := firstProgram.apply₂ f q
  let log := rightCode.apply₁ ((logRun (scriptStep rules)).apply₂ f start)
  let result := (assembleP Source.sourceBuilder).apply₁ log
  lowerCode.apply₁ (leftCode.apply₁ (pred.apply₁ result))

def buildEq (hp : Proof Δ (.eq (.app f xs) p)) (hg : Proof Δ (.eq (.app q xs) g)) :
    Proof Δ (.eq (.app (build f q) xs) (address p g)) := by
  have start := (binaryComp firstProgram _ _ xs hp hg).eqTrans (firstEquation p g)
  have log := unaryComp .rightCode _ xs (binaryComp (logRun (scriptStep rules)) _ _ xs hp start)
  have out := unaryComp (assembleP Source.sourceBuilder) _ xs log
  exact unaryComp lowerCode _ xs (unaryComp .leftCode _ xs (unaryComp .pred _ xs out))

def refutation (k : Nat) := build (.proj 0) (roots 1 k)
def proofTree (k : Nat) := build (.proj 0) (denial k)

def refutationEq (k : Nat) (p : Term n) :
    Proof Δ (.eq (.unary (refutation k) p) (address p (context k))) := by
  let ys : Fin 1 → Term n := Fin.cases p Fin.elim0
  exact buildEq (xs := ys) (f := .proj 0) (.equation (.proj 0 ys)) (rootsOne k ys)

def proofTreeEq (k : Nat) (p a : Term n) :
    Proof Δ (.eq (.binary (proofTree k) p a) (address p (initialDenial k a))) := by
  let ys : Fin 2 → Term n := Fin.cases p (Fin.cases a Fin.elim0)
  have arg : Proof Δ (.eq (.app (.proj 1) ys) a) := .equation (.proj 1 ys)
  have ctx : Proof Δ (.eq (.app (denial k) ys) (initialDenial k a)) :=
    binaryComp .nodeCode _ _ ys (binaryComp .nodeCode _ _ ys (numeralEquation ys 2) arg)
      (rootsTwo k ys)
  exact buildEq (xs := ys) (f := .proj 0) (.equation (.proj 0 ys)) ctx

def gamma : Nat → Term n
  | 0 => .zero
  | k+1 => .binary .nodeCode
      (rendered (Rename.shapeTerm 0 Term.numeral (.ex (ZF.Boundary.tower k)))) .zero

def gammaEq (k : Nat) : Proof Δ (.eq (translated (context k)) (gamma k)) := by
  cases k with
  | zero => exact emptyTranslation
  | succ k =>
    exact (imageCons (Source.render ZF.Bisimulation.templates)
      (Rename.shapeTerm 0 Term.numeral (.ex (ZF.Boundary.tower k))) .zero).eqTrans
        (mapTwo .nodeCode (.refl _) emptyTranslation)

def refutationValid (k : Nat) (ok : Proof Δ (.eq (.unary (refute k) p) .one)) :
    Proof Δ (certified (.unary (refutation k) p) (gamma k)) :=
  move (refutationEq k p) (gammaEq k).symmEq (contradiction k ok)

def proofTreeValid (k : Nat) (ok : Proof Δ (.eq (.binary (check k) p a) .one)) :
    Proof Δ (certified (.binary (proofTree k) p a) (deniedCtx (rendered a) (gamma k))) :=
  move (proofTreeEq k p a) (mapTwo .nodeCode (.refl _) (gammaEq k).symmEq) (conclusion k ok)

def checkRefutations (k : Nat) : Proof (n := 0) [] (.all (.imp
    (.eq (.unary (refute k) (.var 0)) .one)
    (certified (.unary (refutation k) (.var 0)) (gamma k)))) :=
  .allIntro (.impIntro (refutationValid k assumeEq))

def checkProofs (k : Nat) : Proof (n := 0) [] (.all (.all (.imp
    (.eq (.binary (check k) (.var 1) (.var 0)) .one)
    (certified (.binary (proofTree k) (.var 1) (.var 0))
      (deniedCtx (rendered (.var 0)) (gamma k)))))) :=
  .allIntro (.allIntro (.impIntro (proofTreeValid k assumeEq)))
end TimeTravelZF.Inaccessible.Theory.Compile
