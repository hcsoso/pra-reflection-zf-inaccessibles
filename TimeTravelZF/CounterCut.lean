import TimeTravelZF.CutFrames
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}


def startRule {j : Nat} (lt : j < 11) (p d g t : Term n) :
    let f := atFrame (.numeral j) p d g
    Proof Δ (.eq (.unary (scriptStep rules) (.unary .succ (push f t)))
      (.binary (checkerBranches j) f t)) := by
  let f := atFrame (.numeral j) p d g
  have pos := (predSucc (Δ := Δ) (push f t)).eqTrans (nodeEq _ _)
  exact (openStep _ _).eqTrans ((mapThree .ifZero pos (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans ((mapTwo rules (frontNode f t) (restNode f t)).eqTrans
      (ruleAt lt _ _ _ _))))

def guardPass (r : Term n) (e : Proof Δ (.eq x .one)) :
    Proof Δ (.eq (oneGuard x r) r) := by
  have lo := (mapTwo .sub (.refl .one) e).eqTrans ((subSucc _ _).eqTrans
    ((mapOne .pred (subZero _)).eqTrans (predSucc _)))
  have hi := (mapTwo .sub (.refl (.unary .succ .one)) e).eqTrans ((subSucc _ _).eqTrans
    ((mapOne .pred (subZero _)).eqTrans (predSucc _)))
  have pass := (mapThree .ifZero hi (.refl .zero) (.refl r)).eqTrans (succBranch _ _ _)
  exact (mapThree .ifZero lo pass (.refl .zero)).eqTrans (zeroBranch _ _)

def scopePass (ok : Proof Δ (nonzeroTerm (.binary scopedZF d a))) :
    Proof Δ (.conj (nonzeroTerm (.unary ArityProgram.setArity a))
      (.eq (.binary scopedZF d a) .one)) := by
  have e := scopeOpen d a _ (Proof.refl (Δ := Δ) _)
  have h := needLive (liveEq e ok)
  have b := e.eqTrans (passLive h)
  exact .conjIntro h (b.eqTrans (passLive (needLive (liveEq b ok))))

/-- Forward evaluation of branch 10, with any pending stack. -/
def cutBranch (k p d g t : Term n)
    (scope : Proof Δ (nonzeroTerm (.binary scopedZF d (firstParam p)))) :
    Proof Δ (.eq (.binary (checkerBranches 10) (atFrame k p d g) t)
      (.unary .succ (cutStack p d g t))) := by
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
  have ok := scopePass scope
  exact eq.eqTrans ((passLive (.conjLeft ok)).eqTrans (guardPass _ (.conjRight ok)))

def args (a l p : Term n) := Term.binary .pairCode a (.binary .pairCode l p)
def join (a l p : Term n) := push (.numeral 10) (args a l p)
def pending (p a : Term n) := push (frame p .zero (denied a)) .zero
def entering (l a p : Term n) :=
  Term.unary .succ (push (frame l .zero (push a .zero)) (pending p a))

def stack (p d g b : Term n) := push (frame p d g) b

def cutAt (l p g b : Term n) (scope : Proof Δ (nonzeroTerm (.binary scopedZF d a))) :
    Proof Δ (.eq (.unary (scriptStep rules) (.unary .succ (stack (join a l p) d g b)))
      (.unary .succ (stack l d (push a g) (stack p d (push (negCode a) g) b)))) := by
  have arg := pairFields.left (Γ := Δ) a (.binary .pairCode l p)
  have both := pairFields.right (Γ := Δ) a (.binary .pairCode l p)
  have le := (mapOne .leftCode both).eqTrans (pairFields.left _ _)
  have ri := (mapOne .rightCode both).eqTrans (pairFields.right _ _)
  have ok := liveEq (mapTwo scopedZF (.refl d) arg.symmEq) scope
  refine (startRule (j := 10) (by decide) _ _ _ _).eqTrans ((cutBranch _ _ _ _ _ ok).eqTrans ?_)
  have ctx := mapTwo .nodeCode arg (.refl g)
  have neg := mapTwo .nodeCode (mapTwo .nodeCode (.refl (.unary .succ .one)) arg) (.refl g)
  exact mapOne .succ (mapTwo .nodeCode
    (mapTwo .pairCode le (mapTwo .pairCode (.refl d) ctx))
    (mapTwo .nodeCode (mapTwo .pairCode ri (mapTwo .pairCode (.refl d) neg)) (.refl b)))

def cutStart (l p : Term n) (scope : Proof Δ (nonzeroTerm (.binary scopedZF .zero a))) :
    Proof Δ (.eq (.unary (scriptStep rules) (firstState (join a l p) .zero))
      (entering l a p)) :=
  cutAt l p .zero .zero scope

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
