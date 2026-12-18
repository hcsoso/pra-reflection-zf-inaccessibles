import TimeTravelZF.BoundaryTableRead
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree.Parametric
open Lowering
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt)
open Annotation (consEq)
variable {log : Term n}


variable {op nextOp : Program 2}
open Context (owner)
open Move (form proofAt)

def changeCert (e : Proof Δ (.eq k c)) (h : Proof Δ (valid op N p s log y f x c)) :
    Proof Δ (valid op N p s log y f x k) := by
  have kids := mapOne .rightCode (mapOne .pred e)
  have info := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (mapOne .leftCode (mapOne .pred e))))
  have stampEq := mapTwo .nodeCode
    (mapTwo .pairCode (.refl f) (mapTwo .pairCode (.refl x) (mapTwo .pairCode (.refl y) info)))
    (mapTwo .pairCode (mapOne .leftCode kids) (mapOne .rightCode kids))
  exact .conjIntro (e.eqTrans ((Proof.conjLeft h).eqTrans stampEq.symmEq))
    ((mapTwo (paramCourse (step op)) e (.refl _)).eqTrans (.conjRight h))

def ownerEq (ok : Proof Δ (valid op N p s log y f x c)) :
    Proof Δ (.eq (owner c) y) := by
  have hdr := (mapOne .leftCode (mapOne .pred (Proof.conjLeft ok))).eqTrans (headEq _ _)
  exact Annotation.head (Annotation.tail (Annotation.tail hdr))

def canonical (ok : Proof Δ (valid op N p s log y f x c)) :
    Proof Δ (valid op N p s log (owner c) (form c) (proofAt c) c) := by
  have hdr := (mapOne .leftCode (mapOne .pred (Proof.conjLeft ok))).eqTrans (headEq _ _)
  exact relabel (ownerEq ok).symmEq (Annotation.head hdr).symmEq
    (Annotation.head (Annotation.tail hdr)).symmEq ok


end ProofTree.Parametric
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
