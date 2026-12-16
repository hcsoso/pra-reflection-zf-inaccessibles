import TimeTravelZF.TripAgreementProofTreeDepthRebind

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

namespace Inspect
open NumericLift (rebuild terminal pairEq)

def castRoot (e : Proof Δ (.eq g f))
    (h : Proof Δ (ok s (node (Cert.header f x y z) a b))) :
    Proof Δ (ok s (node (Cert.header g x y z) a b)) :=
  (mapTwo (paramCourse step) (mapTwo .nodeCode (mapTwo .pairCode e (.refl _))
    (.refl _)) (.refl _)).eqTrans h

def flat (old : Proof Δ (valid N p s log y f x c)) (h : Proof Δ (ok s c))
    (same : Proof Δ (compatible f g)) (stop : Proof Δ (Cert.terminalTag g)) :
    Proof Δ (ok s (node (Cert.header g x v (pointer c)) .zero .zero)) :=
  Path.Copy.terminalCheck stop (Atomic.transfer (t := s) (y := x)
    ⟨.refl _,fun h => h,fun h => h⟩ (Proof.conjLeft (Links.weak same)).symmEq
    (.conjLeft (read old h))) (.refl _)

def expose {j : Nat} (e : Proof Δ (compatible f (tagTerm j a))) :
    Proof Δ (.eq (hd f) (.numeral j)) :=
  (Proof.conjLeft (Links.weak e)).eqTrans (headEq _ _)

/-- The target fixes the recursion. The source only needs the same
shape and rank. This covers either direction of substitution. -/
def rebuildAt {y v x c f : Term n} (A : F)
    (old : Proof Δ (valid N p s log y f x c)) (h : Proof Δ (ok s c))
    (same : Proof Δ (compatible f (val (form A)))) :
    Proof Δ (ok s (NumericLift.rebuild A v x c)) := by
  cases A
  case eq => exact flat old h same (NumericLift.terminal 0 (by decide) _)
  case mem => exact flat old h same (NumericLift.terminal 1 (by decide) _)
  case prec => exact flat old h same (NumericLift.terminal 2 (by decide) _)
  case roof => exact flat old h same (NumericLift.terminal 3 (by decide) _)
  case bank => exact flat old h same (NumericLift.terminal 4 (by decide) _)
  case row => exact flat old h same (NumericLift.terminal 5 (by decide) _)
  case numEq => exact flat old h same (NumericLift.terminal 6 (by decide) _)
  case lt => exact flat old h same (NumericLift.terminal 7 (by decide) _)
  case neg => exact flat old h same (NumericLift.terminal 8 (by decide) _)
  case conj A B =>
    have dst := NumericLift.pairEq (Δ := Δ) A B
    have link := Links.join same (Links.formulaEq dst)
    have src := Cert.exposePair (expose link)
    have both := Cert.ordered (Links.join (Links.formulaEq src.symmEq) link)
    have tree := relabel (.refl _) src (.refl _) old
    have data := Proof.conjRight (ProofTree.split tree)
    have kids := split tree h
    exact castRoot dst (combine
      (rebuildAt A (relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft data))
        (.conjLeft kids) (.conjLeft both))
      (rebuildAt B (relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight data))
        (.conjRight kids) (.conjRight both)))
  case ex A =>
    have dst := Library.Encode.tag 10 (ident (Δ := Δ) (form A))
    have link := Links.join same (Links.formulaEq dst)
    have src := Cert.Vault.Dynamic.reveal (j := 9) (expose link)
    have body := Signature.unbind (Links.join (Links.formulaEq src.symmEq) link)
    have tree := relabel (.refl _) src (.refl _) old
    exact castRoot dst (object (rebuildAt A (.conjRight (.conjRight (ProofTree.object tree)))
      (unpackObject tree h) body))
  case exN A =>
    have dst := Library.Encode.tag 11 (ident (Δ := Δ) (form A))
    have link := Links.join same (Links.formulaEq dst)
    have src := Cert.Vault.Dynamic.reveal (j := 10) (expose link)
    have body := Signature.unbindNumber (Links.join (Links.formulaEq src.symmEq) link)
    have tree := relabel (.refl _) src (.refl _) old
    exact castRoot dst (number (rebuildAt A (.conjRight (ProofTree.number tree))
      (unpackNumber tree h) body))
termination_by structural A
end Inspect
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
