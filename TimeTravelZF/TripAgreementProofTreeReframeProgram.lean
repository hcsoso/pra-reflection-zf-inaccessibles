import TimeTravelZF.TripAgreementProofTreeReframeFields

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

def atNode (c table w : Term n) :=
  node (header (form c) (proofAt c) (frame w (owner c)) (pointer c))
    (.ternary .readTable c table (lhs c)) (.ternary .readTable c table (rhs c))

def update : Program 3 := Test.term (atNode (.var 0) (.var 1) (.var 2))
def run (w c : Term n) := Term.binary (paramCourse update) c w

def updateEq (c table w : Term n) :
    Proof Δ (.eq (.ternary update c table w) (atNode c table w)) := by
  have e := Test.termEq (Δ := Δ) (input c table w) (atNode (.var 0) (.var 1) (.var 2))
  refine e.eqTrans ?_
  simp only [atNode,node,header,form,proofAt,frame,owner,pointer,details,Env.packed,Env.obj,Env.nums,
    lhs,rhs,hd,tl,pair,fst,snd,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst]
  exact .refl _

def runEq (w : Term n) (ok : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (.eq (run w c) (node (header f x (frame w y) (pointer c)) (run w (lhs c)) (run w (rhs c)))) := by
  have shape := Proof.conjLeft ok
  have head := (mapOne .leftCode (mapOne .pred shape)).eqTrans (headEq _ _)
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  refine (courseEquation update c w).eqTrans ((updateEq c _ w).eqTrans ?_)
  refine mapTwo .nodeCode (mapTwo .pairCode (Annotation.head head) (mapTwo .pairCode
    (Annotation.head (Annotation.tail head)) (mapTwo .pairCode ?_ (.refl _))))
    (mapTwo .pairCode (paramRead update w left) (paramRead update w right))
  have e := mapOne bindings (Context.ownerEq ok)
  exact mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapOne .leftCode e) (mapOne .rightCode e))))

def samePacket (w : Term n) (ok : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (.eq (pointer (run w c)) (pointer c)) :=
  (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .leftCode
    (mapOne .pred (runEq w ok)))))).eqTrans (packetEq _ _ _ _ _ _)
end Reframe
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
