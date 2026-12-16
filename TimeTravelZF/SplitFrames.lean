import TimeTravelZF.LowerSplit

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan
open Script.Scan

def splitStack (p d g t : Term n) :=
  push (frame (.unary .leftCode (rightScript p)) d (push (negCode (firstParam p)) g))
    (push (frame (.unary .rightCode (rightScript p)) d (push (negCode (leftScript p)) g)) t)

def splitBranchFacts (k p d g t : Term n)
    (live : Proof Δ (nonzeroTerm (.binary (checkerBranches 6) (atFrame k p d g) t))) :
    Proof Δ (.conj (present g (negCode (sourceJoin (firstParam p) (leftScript p))))
      (.eq (.binary (checkerBranches 6) (atFrame k p d g) t)
        (.unary .succ (splitStack p d g t)))) := by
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
  have pair := unaryComp .rightCode _ xs scripts
  have l := frameBuild (unaryComp .leftCode _ xs pair) depth
    (binaryComp .nodeCode _ _ xs (fixedEq 2 a) c)
  have r := frameBuild (unaryComp .rightCode _ xs pair) depth
    (binaryComp .nodeCode _ _ xs (fixedEq 2 b) c)
  have stack := unaryComp .succ _ xs
    (binaryComp .nodeCode _ _ xs l (binaryComp .nodeCode _ _ xs r tail))
  have joined := fixedEq 3 (binaryComp .pairCode _ _ xs a b)
  have gated := guardValue (binaryComp .contextMember _ _ xs c (fixedEq 2 joined)) stack
  have test := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs b)
    (.equation (.zero xs)) gated
  have eq := ternaryComp .ifZero _ (.zero 2) _ xs (unaryComp ArityProgram.setArity _ xs a)
    (.equation (.zero xs)) test
  have first := eq.eqTrans (passLive (needLive (liveEq eq live)))
  have second := first.eqTrans (passLive (needLive (liveEq first live)))
  have h := guardFacts (liveEq second live)
  exact .conjIntro (.conjLeft h) (second.eqTrans (.conjRight h))


def negativeContext (a g : Term n) :
    Proof Δ (.eq (translated (push (negCode a) g)) (deniedCtx (rendered a) (translated g))) :=
  (imageCons (Source.render ZF.Bisimulation.templates) (negCode a) g).eqTrans
    (mapTwo .nodeCode (renderNeg a) (.refl _))

def negativeJoin (a b : Term n) :
    Proof Δ (.eq (rendered (negCode (sourceJoin a b))) (tagTerm 8 (targetJoin (rendered a) (rendered b)))) :=
  (renderNeg _).eqTrans (mapTwo .nodeCode (.refl _) (renderJoin a b))

def normalizedSplit {q : Program 3} (cuts : Includes cutRule q)
    (keep : Includes insertedRule q) (stop : Includes splitRule q) (make : Program 3) :
    Constructor 6 make (normalized q) where
  derive := by
    intro m Γ p d g t a b x s scope live ok
    have facts := splitBranchFacts (.numeral 6) p d g t live
    have frames : Proof Γ (checked (guarded (normalized q)) (splitStack p d g t) a b) :=
      (mapThree (check (guarded (normalized q))) (Proof.conjRight facts).symmEq
        (.refl a) (.refl b)).eqTrans ok
    have first := Script.Scan.pop (guarded (normalized q)) frames
    have second := Script.Scan.pop (guarded (normalized q)) first.rest
    have mem := Proof.conjLeft facts
    have parts := joinScope (a := firstParam p) (b := leftScript p)
      (liveEq (negScope d _) (memberScope scope mem))
    have u := liveEq (negScope d (firstParam p)).symmEq (Proof.conjLeft parts)
    have v := liveEq (negScope d (leftScript p)).symmEq (Proof.conjRight parts)
    have left := readNormalized (scopeCons u scope) first.row
    have right := readNormalized (scopeCons v scope) second.row
    have no := memTransport (.refl _) (negativeJoin (firstParam p) (leftScript p)).symmEq
      (translateMember mem)
    have target := lowerSplitIntro cuts keep stop no
      (transport (.refl _) (negativeContext (firstParam p) g).symmEq left)
      (transport (.refl _) (negativeContext (leftScript p) g).symmEq right)
    have out := (mapOne lowerCode (sourceBinaryEq (Δ := Γ) 2 4 (firstParam p) (leftScript p)
      g (hd a) (hd (tl a)))).eqTrans (lowerSplitEq _ _ _ _ _)
    exact (normalizedEq q (.binary .nodeCode (.numeral 6) p) d g _ _).eqTrans
      (transport out (.refl _) target)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
