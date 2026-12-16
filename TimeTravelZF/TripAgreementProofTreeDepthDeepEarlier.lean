import TimeTravelZF.TripAgreementProofTreeDepthDeepTest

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Deep
open Cert.Vault.Correspondence (agreement)
variable {dst : Term n}

namespace CompareTrees
open Context (owner)
open Move (proofAt)
variable {send : Bool}

def headerAt (tree : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (.conj (.eq (Move.form c) f) (.eq (proofAt c) x)) := by
  have hdr := (mapOne .leftCode (mapOne .pred (Proof.conjLeft tree))).eqTrans (headEq _ _)
  exact .conjIntro (Annotation.head hdr) (Annotation.head (Annotation.tail hdr))

def imageEq (send : Bool) (k : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (image send k x) (image send k y)) := by
  cases send
  · exact e
  · exact mapTwo sendCode e (.refl _)

def pack (src : Proof Δ (valid N p s log y f x c)) (dstTree : Proof Δ (valid N p dst log w g z d))
    (same : Proof Δ (compatible f g)) (link : Proof Δ (agreement y w f g))
    (eq : Proof Δ (.eq z (image send k x))) (h : Proof Δ (ok c)) :
    Proof Δ (premise send N p s log dst k c d) := by
  have a := headerAt src
  have b := headerAt dstTree
  have ey := mapOne .rightCode (mapOne bindings (Context.ownerEq src))
  have ew := mapOne .rightCode (mapOne bindings (Context.ownerEq dstTree))
  exact .conjIntro (Move.canonical src) (.conjIntro (Move.canonical dstTree)
    (.conjIntro (Links.join (formulaEq (.conjLeft a))
        (Links.join same (formulaEq (Proof.conjLeft b).symmEq)))
      (.conjIntro ((Cert.Vault.Frozen.codeEq ey (.conjLeft a)).eqTrans
          (link.eqTrans (Cert.Vault.Frozen.codeEq ew (.conjLeft b)).symmEq))
        (.conjIntro ((Proof.conjRight b).eqTrans (eq.eqTrans
          (imageEq send k (Proof.conjRight a).symmEq))) h))))

def earlier (ih : Proof Δ (below send N p s log dst k i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (pair c d))))
    (src : Proof Δ (valid N p s log y f x c)) (dstTree : Proof Δ (valid N p dst log w g z d))
    (same : Proof Δ (compatible f g)) (link : Proof Δ (agreement y w f g))
    (eq : Proof Δ (.eq z (image send k x))) (h : Proof Δ (ok c)) : Proof Δ (ok d) := by
  have l := pairFields.left (Γ := Δ) c d
  have r := pairFields.right (Γ := Δ) c d
  have root := pack (Path.changeCert l src) (Path.changeCert r dstTree) same link eq
    ((mapTwo (paramCourse Deep.step) l (.refl .zero)).eqTrans h)
  exact (mapTwo (paramCourse Deep.step) r.symmEq (.refl .zero)).eqTrans
    (.impElim (extract ih lt) root)

def leftBound (src : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (Internal.lower c (.unary .succ (lhs c))) :=
  replaceBound (Proof.conjLeft src).symmEq (.refl _) (leftSmaller _ _ _)

def rightBound (src : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (Internal.lower c (.unary .succ (rhs c))) :=
  replaceBound (Proof.conjLeft src).symmEq (.refl _) (rightSmaller _ _ _)
end CompareTrees
end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
