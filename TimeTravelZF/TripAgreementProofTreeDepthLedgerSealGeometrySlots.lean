import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryTriggers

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


namespace Seal.GeometrySlots
open Ledger.Slots (rewriteF pairLit)


def castRoot (e : Proof Δ (.eq g f))
    (h : Proof Δ (Geometry.ok labels s (node (header f x y z) a b))) :
    Proof Δ (Geometry.ok labels s (node (header g x y z) a b)) :=
  (mapTwo (paramCourse Geometry.step) (mapTwo .nodeCode (mapTwo .pairCode e (.refl _))
    (.refl _)) (.refl _)).eqTrans h

set_option maxHeartbeats 1500000 in
def rebuildAt {y v x c : Term n} (A : F) {σ τ : Nat → Nat} (ρ π : Nat → Num)
    (e : ObjectLift.Bindings Δ σ τ y v)
    (old : Proof Δ (valid N p s log y (val (form (rewriteF A σ ρ))) x c))
    (h : Proof Δ (Geometry.ok labels s c)) :
    Proof Δ (Geometry.ok labels s (NumericLift.rebuild (rewriteF A τ π) v x c)) := by
  cases A
  case eq i j =>
    exact castRoot (pairLit Δ 0 (τ i) (τ j))
      (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
  case mem i j =>
    have src := pairLit Δ 1 (σ i) (σ j)
    have tree := relabel (.refl _) src (.refl _) old
    have root := Proof.conjLeft (Geometry.read tree h)
    have prev := Proof.impElim (Proof.conjLeft root) (headEq _ _)
    have l := Ledger.Slots.point (e.actual i) (leftField 1 _ (.numeral (σ j))) (leftField 1 _ (.numeral (τ j)))
    have r := Ledger.Slots.point (e.actual j) (rightField 1 (.numeral (σ i)) _) (rightField 1 (.numeral (τ i)) _)
    have next := Geometry.change l r (.refl _) prev
    exact castRoot (pairLit Δ 1 (τ i) (τ j)) (Geometry.leaf (by decide)
      (.conjIntro (.impIntro (PRA.under _ next)) (.conjIntro (inactive (j := 4) (by decide)) (inactive (by decide)))))
  case prec i j =>
    exact castRoot (pairLit Δ 2 (τ i) (τ j))
      (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
  case roof i =>
    exact castRoot (Encode.tag 3 (numeralEquation Encode.args (τ i)))
      (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
  case bank i =>
    have src := Encode.tag 4 (numeralEquation (Δ := Δ) Encode.args (σ i))
    have tree := relabel (.refl _) src (.refl _) old
    have root := Proof.conjLeft (Geometry.read tree h)
    have prev := Proof.impElim (Proof.conjLeft (Proof.conjRight root)) (headEq _ _)
    have pt := Ledger.Slots.point (e.actual i) (tailEq (.numeral 4) _) (tailEq (.numeral 4) _)
    have next := TriggerDraw.shiftEdge (.refl _) pt prev
    exact castRoot (Encode.tag 4 (numeralEquation Encode.args (τ i))) (Geometry.leaf (by decide)
      (.conjIntro (inactive (j := 1) (by decide)) (.conjIntro (.impIntro (PRA.under _ next)) (inactive (by decide)))))
  case row t i =>
    have src := Encode.tag 5 (Encode.join (ident (Δ := Δ) (num (subTerm ρ t))) (numeralEquation Encode.args (σ i)))
    have tree := relabel (.refl _) src (.refl _) old
    have root := Proof.conjLeft (Geometry.read tree h)
    have prev := Proof.impElim (Proof.conjRight (Proof.conjRight root)) (headEq _ _)
    have pt := Ledger.Slots.point (e.actual i) (rightField 5 (val (num (subTerm ρ t))) _)
      (rightField 5 (val (num (subTerm π t))) _)
    have next := TraceOrder.reindex (.refl _) pt prev
    exact castRoot (Encode.tag 5 (Encode.join (ident (num (subTerm π t))) (numeralEquation Encode.args (τ i))))
      (Geometry.leaf (by decide) (.conjIntro (inactive (j := 1) (by decide))
        (.conjIntro (inactive (j := 4) (by decide)) (.impIntro (PRA.under _ next)))))
  case numEq a b =>
    exact castRoot (Encode.tag 6 (Encode.join (ident (num (subTerm π a))) (ident (num (subTerm π b)))))
      (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
  case lt a b =>
    exact castRoot (Encode.tag 7 (Encode.join (ident (num (subTerm π a))) (ident (num (subTerm π b)))))
      (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
  case neg A =>
    exact castRoot (Encode.tag 8 (ident (form (rewriteF A τ π))))
      (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
  case conj A B =>
    have src := NumericLift.pairEq (Δ := Δ) (rewriteF A σ ρ) (rewriteF B σ ρ)
    have dst := NumericLift.pairEq (Δ := Δ) (rewriteF A τ π) (rewriteF B τ π)
    have tree := relabel (.refl _) src (.refl _) old
    have kids := Proof.conjRight (ProofTree.split tree)
    have chk := Geometry.split tree h
    have l := rebuildAt A ρ π e
      (relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft chk)
    have r := rebuildAt B ρ π e
      (relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight chk)
    exact castRoot dst (Geometry.combine l r)
  case ex A =>
    have src := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up σ) ρ)))
    have dst := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up τ) π)))
    have tree := relabel (.refl _) src (.refl _) old
    have kid := ProofTree.object tree
    have sub := rebuildAt A ρ π (e.obj _) (.conjRight (.conjRight kid))
      (Geometry.unpackObject tree h)
    exact castRoot dst (Geometry.object sub)
  case exN A =>
    have src := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A σ (Aux.under ρ))))
    have dst := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A τ (Aux.under π))))
    have tree := relabel (.refl _) src (.refl _) old
    have kid := ProofTree.number tree
    have sub := rebuildAt A (Aux.under ρ) (Aux.under π) (e.num _) (.conjRight kid)
      (Geometry.unpackNumber tree h)
    exact castRoot dst (Geometry.number sub)
termination_by structural A

def objects (A : F) {σ τ : Nat → Nat} (e : ObjectLift.Bindings Δ σ τ y v)
    (old : Proof Δ (valid N p s log y (val (form (A.rename σ))) x c))
    (h : Proof Δ (Geometry.ok labels s c)) :
    Proof Δ (Geometry.ok labels s (NumericLift.rebuild (A.rename τ) v x c)) := by
  have r := rebuildAt (labels := labels) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A Signed.Term.var Signed.Term.var e
  simp only [rewriteF,subN_id] at r
  exact r old h

def numbers (A : F) (ρ π : Nat → Num) (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (old : Proof Δ (valid N p s log y (val (form (A.substN ρ))) x c))
    (h : Proof Δ (Geometry.ok labels s c)) :
    Proof Δ (Geometry.ok labels s (NumericLift.rebuild (A.substN π) v x c)) := by
  have bind : ObjectLift.Bindings Δ id id y v :=
    ⟨fun _ => mapTwo getDefault e (.refl _),fun _ => mapTwo getDefault
      (mapTwo (Lists.transform (.proj 1)) e (.refl .one)) (.refl _)⟩
  have r := rebuildAt (labels := labels) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A ρ π bind
  simp only [rewriteF,ObjectLift.identity] at r
  exact r old h
end Seal.GeometrySlots
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
