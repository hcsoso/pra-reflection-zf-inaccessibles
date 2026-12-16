import TimeTravelZF.LinkMapWitness

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Signature
def unbindNumber (ok : Proof Δ (compatible (tagTerm 11 a) (tagTerm 11 b))) : Proof Δ (compatible a b) := by
  have l := binder (Δ := Δ) a (withinNext (withinSelf (.numeral 10)))
  have r := binder (Δ := Δ) b (withinNext (withinSelf (.numeral 10)))
  have e := (Proof.conjLeft l).symmEq.eqTrans ((Proof.conjLeft ok).eqTrans (.conjLeft r))
  exact .conjIntro ((tailEq _ _).symmEq.eqTrans
    ((mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)))
    ((Proof.conjRight l).symmEq.eqTrans ((Proof.conjRight ok).eqTrans (.conjRight r)))
end Signature

namespace Cert.Transport
variable {key other : Term n}

/-- A numerical witness keeps its first coordinate when the evidence
in its second coordinate is sent to a different board. -/
def sendNum (x b k : Term n) : Proof Δ (.eq (.binary sendCode (tagTerm 4 (pair x b)) k)
    (tagTerm 4 (pair x (.binary sendCode b k)))) := by
  let addr := tagTerm 4 (pair x b)
  let ys := input addr (.binary (paramTable Env.sendStep) addr k) k
  have e : Proof Δ (.eq (.app (.proj 0) ys) addr) := .equation (.proj 0 ys)
  have tag := (firstEq e).eqTrans (headEq _ _)
  have body := (moreEq e).eqTrans (tailEq _ _)
  have right := (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys))
    (secondField body)).eqTrans (paramRead Env.sendStep k (rightSmaller (.numeral 4) x b))
  have arg := binaryComp .pairCode _ _ ys (firstField body) right
  refine (courseEquation Env.sendStep addr k).eqTrans ?_
  unfold Env.sendStep
  exact binaryComp .nodeCode _ _ ys tag (skipLt 1 3 _ tag (skipLt 2 2 _ tag
    (skipLt 3 1 _ tag (skipLt 4 0 _ tag (takeLt 4 _ tag arg)))))

def targetNumber (tag : Proof Δ (.eq (hd h) (.numeral 11))) :
    Proof Δ (.eq (firstTarget h) (tl h)) := by
  have diff := (mapTwo .sub (Proof.refl (Δ := Δ) (.numeral 10))
    (tag.eqTrans (numeralSum 10 1).symmEq)).eqTrans (subBound _ _)
  exact (mapThree .ifZero diff (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def numberTag (tag : Proof Δ (.eq (hd f) (.numeral 11))) :
    Proof Δ (.eq f (tagTerm 11 (tl f))) :=
  (Signature.expose (replaceBound tag.symmEq (.refl _) (withinNext (withinSelf _)))).eqTrans
    (mapTwo .nodeCode tag (.refl _))

def numberSent (j : Term n) (eq : Proof Δ (.eq x (tagTerm 4 (pair (lhs x) (rhs x))))) :
    let Y := sent j x
    Proof Δ (.conj (.eq Y (tagTerm 4 (pair (lhs Y) (rhs Y))))
      (.eq (sent j (rhs x)) (rhs Y))) := by
  have out := (mapTwo sendCode eq (.refl (.unary .succ j))).eqTrans (sendNum _ _ _)
  have e := (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)
  have L := ((mapOne .leftCode e).eqTrans (pairFields.left _ _)).symmEq
  have R := ((mapOne .rightCode e).eqTrans (pairFields.right _ _)).symmEq
  exact .conjIntro (out.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode L R))) R

def numberFacts (s w h x c : Term n) :=
  Formula.conj (.eq x (tagTerm 4 (pair (lhs x) (rhs x)))) (valid s w (tl h) (rhs x) c)

def openNumber (old : Proof Δ (valid s w f x c)) (tag : Proof Δ (.eq (hd f) (.numeral 11))) :
    Proof Δ (numberFacts s w f x (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (.conjRight (Cert.read old))))) tag

def descendNumber (ih : Proof Δ (below N p s y z j a d u v key other l log k (address c h)))
    (call : Proof Δ (Denials.usable N p s y z j a d u v key other l))
    (old : Proof Δ (valid (world N p s) (pair log k) f x c))
    (same : Proof Δ (compatible f h))
    (bound : Proof Δ (Internal.lower (Denials.rank other) (Denials.rank f)))
    (tag : Proof Δ (.eq (hd h) (.numeral 11))) :
    Proof Δ (numberFacts (world N p (result s a d u v j z)) (pair log k) h (sent j x)
      (child c h (prior a u j c h) (lhs c) (firstTarget h))) := by
  have src := (Proof.conjLeft (weak same)).eqTrans tag
  have F := numberTag src
  have H := numberTag tag
  have part := Signature.unbindNumber (Links.join (formulaEq F.symmEq) (Links.join same (formulaEq H)))
  have data := openNumber old src
  have grade := (mapOne gradeCode F).eqTrans (Denials.binderRank 1 _)
  have lt := Compare.smaller
    (replaceBound (Proof.conjLeft old).symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound H.symmEq (.refl _) (bodySmaller _ _))
  have sentEq := numberSent j (Proof.conjLeft data)
  have carried := earlier ih lt call (Proof.conjRight data) part (replaceBound (.refl _) grade bound)
  have redirect := mapThree .readTable (.refl (address c h)) (.refl (prior a u j c h))
    (mapTwo .pairCode (.refl (lhs c)) (targetNumber tag))
  exact .conjIntro (.conjLeft sentEq) (replaceTree (redirect.eqTrans (readChild a u j lt))
    (relabel (.refl _) (Proof.conjRight sentEq) carried))
end Cert.Transport

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
