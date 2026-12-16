import TimeTravelZF.InstScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Inst
open Script.Scan ZF.Bisimulation

def negInst (p : Term n) := negCode (.binary formulaInstantiate (firstParam p) (leftScript p))
def stack (p d g t : Term n) := push (frame (rightScript p) d (push (negInst p) g)) t

def facts (k p d g t : Term n)
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 8) (atFrame k p d g) t))) :
    Proof Δ (.conj (Internal.lower d (.unary .succ (leftScript p)))
      (.conj (present g (negCode (existsCode (firstParam p))))
        (.eq (.binary (checkerBranches 8) (atFrame k p d g) t)
          (.unary .succ (stack p d g t))))) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have x : Proof Δ (.eq (.app (.proj 0) xs) (atFrame k p d g)) := .equation (.proj 0 xs)
  have tail : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have a : Proof Δ (.eq (.app Source.headP xs) (firstParam p)) := headParam _ _ _ _ _
  have param : Proof Δ (.eq (.app Source.param xs) p) := paramEq _ _ _ _ _
  have c : Proof Δ (.eq (.app Source.gammaP xs) g) := gammaEq _ _ _ _ _
  have fields := (unaryComp .rightCode _ xs x).eqTrans (pairFields.right _ _)
  have depth := (unaryComp .leftCode _ xs fields).eqTrans (pairFields.left _ _)
  have scripts := unaryComp .rightCode _ xs param
  have b := unaryComp .leftCode _ xs scripts
  have neg := fixedEq 2 (binaryComp formulaInstantiate _ _ xs a b)
  have l := frameBuild (unaryComp .rightCode _ xs scripts) depth
    (binaryComp .nodeCode _ _ xs neg c)
  have next := unaryComp .succ _ xs (binaryComp .nodeCode _ _ xs l tail)
  have gate := guardValue (binaryComp .contextMember _ _ xs c (fixedEq 2 (fixedEq 4 a))) next
  have test := ternaryComp .ifZero _ (.zero 2) _ xs (binaryComp .sub _ _ xs depth b)
    (.equation (.zero xs)) gate
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) test
  have first := eq.eqTrans (passLive (needLive (liveEq eq live)))
  have pos := needLive (liveEq first live)
  have second := first.eqTrans (passLive pos)
  have h := guardFacts (liveEq second live)
  exact .conjIntro (bigger pos) (.conjIntro (.conjLeft h) (second.eqTrans (.conjRight h)))

def context (p g : Term n) {d : Term n} (valid : Proof Δ (fitsAt (.unary .succ d) (firstParam p))) :
    Proof Δ (.eq (translated (push (negInst p) g))
      (deniedCtx (result (rendered (firstParam p)) (leftScript p)) (translated g))) := by
  have e := Commute.renameFormula instantiateIndex (leftScript p) valid
  have f := (renderNeg _).eqTrans (mapTwo .nodeCode (.refl _) e)
  exact (imageCons (Source.render templates) (negInst p) g).eqTrans (mapTwo .nodeCode f (.refl _))

def inputs {q : Program 3} (k p d g t a b : Term n) (sc : Proof Δ (inScope d g))
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 8) (atFrame k p d g) t)))
    (ok : Proof Δ (inputOK (normalized q) (.binary (checkerBranches 8) (atFrame k p d g) t) a b)) :
    Proof Δ (.conj (present (translated g) (denied (rendered (firstParam p))))
      (provesAt q (lowered (hd a))
        (deniedCtx (result (rendered (firstParam p)) (leftScript p)) (translated g)))) := by
  have f := facts k p d g t live
  have mem := Proof.conjLeft (Proof.conjRight f)
  have frames : Proof Δ (checked (guarded (normalized q)) (stack p d g t) a b) :=
    (mapThree (check (guarded (normalized q))) (Proof.conjRight (Proof.conjRight f)).symmEq
      (.refl a) (.refl b)).eqTrans ok
  have valid := existsScope (d := d) (a := firstParam p)
    (liveEq (negScope d _) (memberScope sc mem))
  have neg := liveEq (negScope d _).symmEq (scope valid (Proof.conjLeft f))
  have child := readNormalized (scopeCons neg sc) (Script.Scan.pop _ frames).row
  have e := (renderNeg (Δ := Δ) (existsCode (firstParam p))).eqTrans
    (mapTwo .nodeCode (.refl _) (renderExists _))
  exact .conjIntro (memTransport (.refl _) e.symmEq (translateMember mem))
    (transport (.refl _) (context p g valid).symmEq child)

end TreeScan.Inst
end TimeTravelZF.Aux.Replay.Numeric.Internal
