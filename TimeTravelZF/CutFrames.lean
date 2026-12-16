import TimeTravelZF.ClashConstructor

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def leftScript (p : Term n) := Term.unary .leftCode (.unary .rightCode p)
def rightScript (p : Term n) := Term.unary .rightCode (.unary .rightCode p)

def cutStack (p d g t : Term n) :=
  push (frame (leftScript p) d (push (firstParam p) g))
    (push (frame (rightScript p) d (push (negCode (firstParam p)) g)) t)

def frameProg (s d g : Program 2) := pairCode.apply₂ s (pairCode.apply₂ d g)

def frameBuild {xs : Fin 2 → Term n} {u v w : Program 2} {s d g : Term n}
    (hs : Proof Δ (.eq (.app u xs) s)) (hd : Proof Δ (.eq (.app v xs) d))
    (hg : Proof Δ (.eq (.app w xs) g)) :
    Proof Δ (.eq (.app (frameProg u v w) xs) (frame s d g)) :=
  binaryComp .pairCode _ _ xs hs (binaryComp .pairCode _ _ xs hd hg)

def cutFacts (k p d g t : Term n)
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 10) (atFrame k p d g) t))) :
    Proof Δ (.conj (.eq (.binary scopedZF d (firstParam p)) .one)
      (.eq (.binary (checkerBranches 10) (atFrame k p d g) t)
        (.unary .succ (cutStack p d g t)))) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app Source.headP xs) (firstParam p)) := headParam _ _ _ _ _
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs x).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have scripts := unaryComp .rightCode _ xs param
  have l := frameBuild (unaryComp .leftCode _ xs scripts) depth (binaryComp .nodeCode _ _ xs a c)
  have r := frameBuild (unaryComp .rightCode _ xs scripts) depth
    (binaryComp .nodeCode _ _ xs (fixedEq 2 a) c)
  have stack := unaryComp .succ _ xs
    (binaryComp .nodeCode _ _ xs l (binaryComp .nodeCode _ _ xs r tail))
  have gated := guardValue (binaryComp scopedZF _ _ xs depth a) stack
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) gated
  have first := eq.eqTrans (passLive (needLive (liveEq eq live)))
  have h := guardFacts (liveEq first live)
  exact .conjIntro (.conjLeft h) (first.eqTrans (.conjRight h))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
