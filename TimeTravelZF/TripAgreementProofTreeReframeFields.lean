import TimeTravelZF.TripAgreementProofTreeStoreTriggers

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Reframe
open Context (owner equalEnv)
open Move (form proofAt)

def frame (w y : Term n) :=
  Env.packed (fst w) (fst (snd w)) (fst (snd (snd w))) (pair (Env.obj y) (Env.nums y))

def agreesWith (w y : Term n) : Proof Δ (equalEnv (frame w y) y) :=
  Env.unpack (.refl _)

def recover (e : Proof Δ (equalEnv w y)) : Proof Δ (.eq (frame w y) w) := by
  have b := (mapTwo .pairCode (Proof.conjLeft e).symmEq (Proof.conjRight e).symmEq).eqTrans
    ((PairRange.allPairs (.unary bindings w)).eqTrans (Env.bindingsEq w))
  have d := (mapTwo .pairCode (.refl _) b).eqTrans (PairRange.allPairs (snd (snd w)))
  have k := (mapTwo .pairCode (.refl _) d).eqTrans (PairRange.allPairs (snd w))
  exact (mapTwo .pairCode (.refl _) k).eqTrans (PairRange.allPairs w)

def extend (num : Bool) (w v : Term n) :
    Proof Δ (.eq (Env.extended num w v)
      (Env.packed (fst w) (fst (snd w)) (fst (snd (snd w)))
        (pair (if num then Env.obj w else push v (Env.obj w))
          (if num then push v (Env.nums w) else Env.nums w)))) := by
  let ys : Fin 2 → Term n := Fin.cases w (Fin.cases v Fin.elim0)
  have old : Proof Δ (.eq (.app (.proj 0) ys) w) := .equation (.proj 0 ys)
  have val : Proof Δ (.eq (.app (.proj 1) ys) v) := .equation (.proj 1 ys)
  have tail := unaryComp .rightCode _ ys old
  have data := unaryComp .rightCode _ ys tail
  have env := (unaryComp .rightCode _ ys data).eqTrans (Env.bindingsEq w).symmEq
  have a := unaryComp .leftCode _ ys env
  have b := unaryComp .rightCode _ ys env
  have kind := unaryComp .leftCode _ ys old
  have key := unaryComp .leftCode _ ys tail
  have arg := unaryComp .leftCode _ ys data
  cases num
  · exact (binaryComp .pairCode _ _ ys kind (binaryComp .pairCode _ _ ys key
      (binaryComp .pairCode _ _ ys arg
        (binaryComp .pairCode _ _ ys (binaryComp .nodeCode _ _ ys val a) b))))
  · exact (binaryComp .pairCode _ _ ys kind (binaryComp .pairCode _ _ ys key
      (binaryComp .pairCode _ _ ys arg
        (binaryComp .pairCode _ _ ys a (binaryComp .nodeCode _ _ ys val b)))))


def commute (num : Bool) (w y v : Term n) :
    Proof Δ (.eq (frame w (Env.extended num y v)) (Env.extended num (frame w y) v)) := by
  have h := agreesWith (Δ := Δ) w y
  have e := Env.extendEq (Δ := Δ) num y v
  have k : Proof Δ (.eq (snd (frame w y))
      (pair (fst (snd w)) (pair (fst (snd (snd w))) (pair (Env.obj y) (Env.nums y))))) := pairFields.right _ _
  have d := (mapOne .rightCode k).eqTrans (pairFields.right _ _)
  refine Proof.eqTrans ?_ (extend num (frame w y) v).symmEq
  refine mapTwo .pairCode (pairFields.left _ _).symmEq (mapTwo .pairCode
    ((mapOne .leftCode k).eqTrans (pairFields.left _ _)).symmEq (mapTwo .pairCode
      ((mapOne .leftCode d).eqTrans (pairFields.left _ _)).symmEq (mapTwo .pairCode ?_ ?_)))
  · refine Proof.eqTrans (.conjLeft e) ?_
    cases num
    · exact mapTwo .nodeCode (.refl _) (Proof.conjLeft h).symmEq
    · exact (Proof.conjLeft h).symmEq
  · refine Proof.eqTrans (.conjRight e) ?_
    cases num
    · exact (Proof.conjRight h).symmEq
    · exact mapTwo .nodeCode (.refl _) (Proof.conjRight h).symmEq

def rowAt (w : Term n) (old : Proof Δ (row testAt (baseAt N p s log y (Env.obj y)) f x z)) :
    Proof Δ (row testAt (baseAt N p s log (frame w y) (Env.obj (frame w y))) f x z) :=
  Track.Batch.give (.impIntro (Context.callerEnv (agreesWith _ _)
    (.impElim (PRA.under _ (Track.Batch.take old)) assumeEq)))
end Reframe
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
