import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealEdges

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

namespace Seal.Marks
open Ledger.Slots (rewriteF pairLit)
variable {tape bound : Term n}

def castRoot (e : Proof Δ (.eq g f))
    (h : Proof Δ (Seal.Tree.ok labels tape bound s (node (header f x y z) a b))) :
    Proof Δ (Seal.Tree.ok labels tape bound s (node (header g x y z) a b)) :=
  (mapTwo (paramCourse Seal.Tree.step) (mapTwo .nodeCode (mapTwo .pairCode e (.refl _))
    (.refl _)) (.refl _)).eqTrans h

def pairLeaf {q : Nat} (lt : q < 9) {i j a b : Nat}
    (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (r : Proof Δ (.eq (Facts.pt y (.numeral j)) (Facts.pt v (.numeral b))))
    (old : Proof Δ (valid N p s log y (tagTerm q (pair (.numeral i) (.numeral j))) x c))
    (h : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (node (header (tagTerm q (pair (.numeral a) (.numeral b))) x v z) .zero .zero)) := by
  have left := Ledger.Slots.point l (leftField q _ (.numeral j)) (leftField q _ (.numeral b))
  have right := Ledger.Slots.point r (rightField q (.numeral i) _) (rightField q (.numeral a) _)
  have he := (headEq (Δ := Δ) (.numeral q) (pair (.numeral i) (.numeral j))).eqTrans
    (headEq (.numeral q) (pair (.numeral a) (.numeral b))).symmEq
  have src := Proof.conjLeft (Seal.Tree.read old h)
  let P : Formula n := Formula.eq (hd (tagTerm q (pair (.numeral a) (.numeral b)))) .one
  have pt := mapTwo getDefault (Proof.refl (dots s)) right
  have flag := mapOne .leftCode pt
  have name := mapTwo getDefault (Proof.refl labels) (mapOne .leftCode (mapOne .rightCode pt))
  refine Tree.leaf lt (.impIntro (mapAt (PRA.under P flag) (PRA.under P name)
    (.impElim (PRA.under P src) ((PRA.under P he).eqTrans assumeEq)) ?_))
  intro A B data
  exact reindex (PRA.under A (PRA.under B (PRA.under P left)))
    (PRA.under A (PRA.under B (PRA.under P right))) (.refl _) data

set_option maxHeartbeats 1500000 in
def rebuildAt {y v x c : Term n} (A : F) {σ τ : Nat → Nat} (ρ π : Nat → Num)
    (e : ObjectLift.Bindings Δ σ τ y v)
    (old : Proof Δ (valid N p s log y (val (form (rewriteF A σ ρ))) x c))
    (h : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (NumericLift.rebuild (rewriteF A τ π) v x c)) := by
  cases A
  case eq i j =>
    exact castRoot (pairLit Δ 0 (τ i) (τ j)) (pairLeaf (by decide) (e.actual i) (e.actual j)
      (relabel (.refl _) (pairLit Δ 0 (σ i) (σ j)) (.refl _) old) h)
  case mem i j =>
    exact castRoot (pairLit Δ 1 (τ i) (τ j)) (pairLeaf (by decide) (e.actual i) (e.actual j)
      (relabel (.refl _) (pairLit Δ 1 (σ i) (σ j)) (.refl _) old) h)
  case prec i j =>
    exact castRoot (pairLit Δ 2 (τ i) (τ j)) (pairLeaf (by decide) (e.actual i) (e.actual j)
      (relabel (.refl _) (pairLit Δ 2 (σ i) (σ j)) (.refl _) old) h)
  case roof i =>
    exact castRoot (Encode.tag 3 (numeralEquation Encode.args (τ i)))
      (Seal.Tree.leaf (by decide) (inactive (j := 1) (by decide)))
  case bank i =>
    exact castRoot (Encode.tag 4 (numeralEquation Encode.args (τ i)))
      (Seal.Tree.leaf (by decide) (inactive (j := 1) (by decide)))
  case row t i =>
    exact castRoot (Encode.tag 5 (Encode.join (ident (num (subTerm π t))) (numeralEquation Encode.args (τ i))))
      (Seal.Tree.leaf (by decide) (inactive (j := 1) (by decide)))
  case numEq a b =>
    exact castRoot (Encode.tag 6 (Encode.join (ident (num (subTerm π a))) (ident (num (subTerm π b)))))
      (Seal.Tree.leaf (by decide) (inactive (j := 1) (by decide)))
  case lt a b =>
    exact castRoot (Encode.tag 7 (Encode.join (ident (num (subTerm π a))) (ident (num (subTerm π b)))))
      (Seal.Tree.leaf (by decide) (inactive (j := 1) (by decide)))
  case neg A =>
    exact castRoot (Encode.tag 8 (ident (form (rewriteF A τ π))))
      (Seal.Tree.leaf (by decide) (inactive (j := 1) (by decide)))
  case conj A B =>
    have src := NumericLift.pairEq (Δ := Δ) (rewriteF A σ ρ) (rewriteF B σ ρ)
    have dst := NumericLift.pairEq (Δ := Δ) (rewriteF A τ π) (rewriteF B τ π)
    have tree := relabel (.refl _) src (.refl _) old
    have kids := Proof.conjRight (ProofTree.split tree)
    have chk := Seal.Tree.split tree h
    have l := rebuildAt A ρ π e
      (relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft chk)
    have r := rebuildAt B ρ π e
      (relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight chk)
    exact castRoot dst (Seal.Tree.combine l r)
  case ex A =>
    have src := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up σ) ρ)))
    have dst := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up τ) π)))
    have tree := relabel (.refl _) src (.refl _) old
    have kid := ProofTree.object tree
    have sub := rebuildAt A ρ π (e.obj _) (.conjRight (.conjRight kid))
      (Seal.Tree.unpackObject tree h)
    exact castRoot dst (Seal.Tree.object sub)
  case exN A =>
    have src := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A σ (Aux.under ρ))))
    have dst := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A τ (Aux.under π))))
    have tree := relabel (.refl _) src (.refl _) old
    have kid := ProofTree.number tree
    have sub := rebuildAt A (Aux.under ρ) (Aux.under π) (e.num _) (.conjRight kid)
      (Seal.Tree.unpackNumber tree h)
    exact castRoot dst (Seal.Tree.number sub)
termination_by structural A

def objects (A : F) {σ τ : Nat → Nat} (e : ObjectLift.Bindings Δ σ τ y v)
    (old : Proof Δ (valid N p s log y (val (form (A.rename σ))) x c))
    (h : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (NumericLift.rebuild (A.rename τ) v x c)) := by
  have r := rebuildAt (labels := labels) (tape := tape) (bound := bound) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A Signed.Term.var Signed.Term.var e
  simp only [rewriteF,subN_id] at r
  exact r old h

def numbers (A : F) (ρ π : Nat → Num) (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (old : Proof Δ (valid N p s log y (val (form (A.substN ρ))) x c))
    (h : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (NumericLift.rebuild (A.substN π) v x c)) := by
  have bind : ObjectLift.Bindings Δ id id y v :=
    ⟨fun _ => mapTwo getDefault e (.refl _),fun _ => mapTwo getDefault
      (mapTwo (Lists.transform (.proj 1)) e (.refl .one)) (.refl _)⟩
  have r := rebuildAt (labels := labels) (tape := tape) (bound := bound) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A ρ π bind
  simp only [rewriteF,ObjectLift.identity] at r
  exact r old h
end Seal.Marks
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
