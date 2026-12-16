import TimeTravelZF.TripAgreementProofTreeDepthLedgerSlots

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
namespace Ledger
variable {labels next flag mark : Term n}

namespace Slots
open Cert.Vault.Correspondence (agreement)
open NumericLift (castLink pairEq rebuild)
def rewriteF (A : F) (σ : Nat → Nat) (ρ : Nat → Num) := (A.rename σ).substN ρ

set_option maxHeartbeats 1500000 in
def rebuildAt {y v x c : Term n} (A : F) {σ τ : Nat → Nat} (ρ π : Nat → Num)
    (e : ObjectLift.Bindings Δ σ τ y v)
    (link : Proof Δ (agreement y v (val (form (rewriteF A σ ρ))) (val (form (rewriteF A τ π)))))
    (old : Proof Δ (valid N p s log y (val (form (rewriteF A σ ρ))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (rewriteF A τ π) v x c)) := by
  cases A
  case eq i j => exact equal (e.actual i) (e.actual j) old h
  case mem i j => exact member (e.actual i) (e.actual j) old h
  case roof i => exact roof (e.actual i) old h
  case bank i => exact bank (e.actual i) old h
  case row t i => exact row (t := subTerm ρ t) (u := subTerm π t) (e.actual i) link old h
  case prec i j =>
    exact castRoot (pairLit Δ 2 (τ i) (τ j)) (TreeCheck.leaf (by decide)
      (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
  case numEq a b =>
    exact castRoot (Encode.tag 6 (Encode.join (Encode.ident (num (subTerm π a)))
      (Encode.ident (num (subTerm π b))))) (TreeCheck.leaf (by decide)
        (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
  case lt a b =>
    exact castRoot (Encode.tag 7 (Encode.join (Encode.ident (num (subTerm π a)))
      (Encode.ident (num (subTerm π b))))) (TreeCheck.leaf (by decide)
        (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
  case neg A =>
    exact castRoot (Encode.tag 8 (Encode.ident (form (rewriteF A τ π)))) (TreeCheck.leaf (by decide)
      (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
  case conj A B =>
    have src := NumericLift.pairEq (Δ := Δ) (rewriteF A σ ρ) (rewriteF B σ ρ)
    have dst := NumericLift.pairEq (Δ := Δ) (rewriteF A τ π) (rewriteF B τ π)
    have tree := relabel (.refl _) src (.refl _) old
    have kids := Proof.conjRight (ProofTree.split tree)
    have chk := TreeCheck.split tree h
    have nums := arithmeticPair (castLink src dst link)
    have l := rebuildAt A ρ π e (.conjLeft nums)
      (relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft chk)
    have r := rebuildAt B ρ π e (.conjRight nums)
      (relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight chk)
    exact castRoot dst (TreeCheck.combine l r)
  case ex A =>
    have src := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up σ) ρ)))
    have dst := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up τ) π)))
    have tree := relabel (.refl _) src (.refl _) old
    have kid := ProofTree.object tree
    have nums := arithmeticObject (lhs x) (lhs x) (castLink src dst link)
    have sub := rebuildAt A ρ π (e.obj _) nums (.conjRight (.conjRight kid))
      (TreeCheck.unpackObject tree h)
    exact castRoot dst (TreeCheck.object sub)
  case exN A =>
    have src := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A σ (Aux.under ρ))))
    have dst := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A τ (Aux.under π))))
    have tree := relabel (.refl _) src (.refl _) old
    have kid := ProofTree.number tree
    have nums := Fusion.Form.openBoth (lhs x) (castLink src dst link)
    have sub := rebuildAt A (Aux.under ρ) (Aux.under π) (e.num _) nums (.conjRight kid)
      (TreeCheck.unpackNumber tree h)
    exact castRoot dst (TreeCheck.number sub)
termination_by structural A

def objects (A : F) {σ τ : Nat → Nat} (e : ObjectLift.Bindings Δ σ τ y v)
    (link : Proof Δ (agreement y v (val (form (A.rename σ))) (val (form (A.rename τ)))))
    (old : Proof Δ (valid N p s log y (val (form (A.rename σ))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (A.rename τ) v x c)) := by
  have r := rebuildAt (labels := labels) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A Signed.Term.var Signed.Term.var e
  simp only [rewriteF,subN_id] at r
  exact r link old h

def numbers (A : F) (ρ π : Nat → Num) (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form (A.substN ρ))) (val (form (A.substN π)))))
    (old : Proof Δ (valid N p s log y (val (form (A.substN ρ))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (A.substN π) v x c)) := by
  have bind : ObjectLift.Bindings Δ id id y v :=
    ⟨fun _ => mapTwo getDefault e (.refl _),fun _ => mapTwo getDefault
      (mapTwo (Lists.transform (.proj 1)) e (.refl .one)) (.refl _)⟩
  have r := rebuildAt (labels := labels) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A ρ π bind
  simp only [rewriteF,ObjectLift.identity] at r
  exact r link old h
end Slots

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
