import TimeTravelZF.ContextLift

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan
open Script.Scan

def witnessStack (p d g t : Term n) :=
  push (frame (.unary .rightCode p) (.unary .succ d) (push (firstParam p) (lifted g))) t

def witnessFacts (k p d g t : Term n)
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 7) (atFrame k p d g) t))) :
    Proof Δ (.conj (present g (existsCode (firstParam p)))
      (.eq (.binary (checkerBranches 7) (atFrame k p d g) t)
        (.unary .succ (witnessStack p d g t)))) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app Source.headP xs) (firstParam p)) := headParam _ _ _ _ _
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs x).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have l := frameBuild (unaryComp .rightCode _ xs param) (unaryComp .succ _ xs depth)
    (binaryComp .nodeCode _ _ xs a (unaryComp (contextMap formulaLift) _ xs c))
  have stack := unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs l tail)
  have gated := guardValue (binaryComp .contextMember _ _ xs c (fixedEq 4 a)) stack
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) gated
  have first := eq.eqTrans (passLive (needLive (liveEq eq live)))
  have h := guardFacts (liveEq first live)
  exact .conjIntro (.conjLeft h) (first.eqTrans (.conjRight h))


def freshFacts (k p d g t : Term n) :
    Proof Δ (.eq (.binary (checkerBranches 4) (atFrame k p d g) t)
      (.unary .succ (push (frame p (.unary .succ d) (lifted g)) t))) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs x).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have l := frameBuild param (unaryComp .succ _ xs depth)
    (unaryComp (contextMap formulaLift) _ xs c)
  exact unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs l tail)

def freshInput {q : Program 3} (k p d g t a b : Term n) (scope : Proof Δ (inScope d g))
    (ok : Proof Δ (inputOK (normalized q) (.binary (checkerBranches 4) (atFrame k p d g) t) a b)) :
    Proof Δ (provesAt q (lowered (hd a)) (translated (lifted g))) := by
  have frames : Proof Δ (checked (guarded (normalized q))
      (push (frame p (.unary .succ d) (lifted g)) t) a b) :=
    (mapThree (check (guarded (normalized q))) (freshFacts k p d g t).symmEq
      (.refl a) (.refl b)).eqTrans ok
  exact readNormalized (liftScope scope) (Script.Scan.pop _ frames).row

def witnessInput {q : Program 3} (k p d g t a b : Term n) (scope : Proof Δ (inScope d g))
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 7) (atFrame k p d g) t)))
    (ok : Proof Δ (inputOK (normalized q) (.binary (checkerBranches 7) (atFrame k p d g) t) a b)) :
    Proof Δ (.conj (present (translated g) (tagTerm 10 (rendered (firstParam p))))
      (provesAt q (lowered (hd a)) (push (rendered (firstParam p)) (translated (lifted g))))) := by
  have facts := witnessFacts k p d g t live
  have frames : Proof Δ (checked (guarded (normalized q)) (witnessStack p d g t) a b) :=
    (mapThree (check (guarded (normalized q))) (Proof.conjRight facts).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have mem := Proof.conjLeft facts
  have body := existsScope (d := d) (a := firstParam p) (memberScope scope mem)
  have child := readNormalized (scopeCons body (liftScope scope)) (Script.Scan.pop _ frames).row
  have ctxEq := imageCons (Δ := Δ) (Source.render ZF.Bisimulation.templates) (firstParam p) (lifted g)
  exact .conjIntro (memTransport (.refl _) (renderExists _).symmEq (translateMember mem))
    (transport (.refl _) ctxEq.symmEq child)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
