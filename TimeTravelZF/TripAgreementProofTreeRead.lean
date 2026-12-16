import TimeTravelZF.TripAgreementProofTreeCheck

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Lowering
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
def equation (N p s log f x y z a b : Term n) :
    Proof Δ (.eq (value N p s log (node (header f x y z) a b))
      (.app (Test.code schema) (vals N p s log f x y z a b (value N p s log a) (value N p s log b)))) := by
  let h := header f x y z
  let i := node h a b
  let base := config N p s log
  let ys := input i (.binary (paramTable step) i base) base
  have data : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have env : Proof Δ (.eq (.app (.proj 2) ys) base) := .equation (.proj 2 ys)
  have e1 := (unaryComp .rightCode _ ys env).eqTrans (pairFields.right _ _)
  have e2 := (unaryComp .rightCode _ ys e1).eqTrans (pairFields.right _ _)
  have head := (firstEq data).eqTrans (headEq _ _)
  have rest := (unaryComp .rightCode _ ys head).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have kids := (moreEq data).eqTrans (tailEq _ _)
  have A := (unaryComp .leftCode _ ys kids).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys kids).eqTrans (pairFields.right _ _)
  have ca := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) A).eqTrans
    (paramRead step base (leftSmaller h a b))
  have cb := (ternaryComp .readTable _ (.proj 1) _ ys data (.equation (.proj 1 ys)) B).eqTrans
    (paramRead step base (rightSmaller h a b))
  refine (courseEquation step i base).eqTrans ?_
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ys fields)
    (ys := vals N p s log f x y z a b (value N p s log a) (value N p s log b)) (.equation (.comp _ fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys env).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys e1).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys e2).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys e2).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys head).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
    (consEq A (consEq B (consEq ca (consEq cb (fun j => Fin.elim0 j))))))))))))

def read (ok : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (facts N p s log f x y (pointer c) (lhs c) (rhs c)) := by
  have e := (mapTwo (paramCourse step) (Proof.conjLeft ok).symmEq
    (.refl (config N p s log))).eqTrans (Proof.conjRight ok)
  unfold facts
  rw [← inst]
  exact (Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans e)

def packetEq (f x y z a b : Term n) :
    Proof Δ (.eq (pointer (node (header f x y z) a b)) z) := by
  have e : Proof Δ (.eq (details (node (header f x y z) a b)) (pair y z)) :=
    (mapOne .rightCode ((mapOne .rightCode (headEq _ _)).eqTrans (pairFields.right _ _))).eqTrans
      (pairFields.right _ _)
  exact (mapOne .rightCode e).eqTrans (pairFields.right _ _)

def rootEq (f x y z a b : Term n) :
    Proof Δ (stamp y f x (node (header f x y z) a b)) := by
  let c := node (header f x y z) a b
  have e := mapTwo .pairCode (Proof.refl (Δ := Δ) f) (mapTwo .pairCode (.refl x)
    (mapTwo .pairCode (.refl y) (packetEq f x y z a b).symmEq))
  exact mapTwo .nodeCode e ((tailEq _ _).symmEq.eqTrans (PairRange.allPairs (tl c)).symmEq)

def make (ok : Proof Δ (facts N p s log f x y z a b)) :
    Proof Δ (valid N p s log y f x (node (header f x y z) a b)) := by
  unfold facts at ok
  rw [← inst] at ok
  exact .conjIntro (rootEq _ _ _ _ _ _) ((equation _ _ _ _ _ _ _ _ _ _).eqTrans
    ((Test.correct _ free).give ok))

def relabel (ey : Proof Δ (.eq y w)) (ef : Proof Δ (.eq f g)) (ex : Proof Δ (.eq x t))
    (ok : Proof Δ (valid N p s log y f x c)) : Proof Δ (valid N p s log w g t c) :=
  .conjIntro ((Proof.conjLeft ok).eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode ef (mapTwo .pairCode ex (mapTwo .pairCode ey (.refl _)))) (.refl _))) (.conjRight ok)

def active (ok : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (row testAt (baseAt N p s log y (Env.obj y)) f x (pointer c)) :=
  .conjLeft (read ok)
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
