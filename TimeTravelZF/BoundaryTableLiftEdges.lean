import TimeTravelZF.BoundaryTableLift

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

namespace Seal.TableEdges
open TimeTravelZF.Inaccessible.Deduction.Permanent
open Seal.Edges (castRoot)
open Ledger.Slots (rewriteF pairLit)
variable {tape bound : Term n}

def split (tree : Proof Δ (Parametric.valid ByTable.testAt N p s log y (tagTerm 9 f) x c)) (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (.conj (Physical.ok s (lhs c)) (Physical.ok s (rhs c))) :=
  .impElim (.conjLeft (.conjRight (Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.readPhysical tree h))) (headEq _ _)

def unpackObject (tree : Proof Δ (Parametric.valid ByTable.testAt N p s log y (tagTerm 10 f) x c)) (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.readPhysical tree h)))) (headEq _ _)

def unpackNumber (tree : Proof Δ (Parametric.valid ByTable.testAt N p s log y (tagTerm 11 f) x c)) (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.readPhysical tree h)))) (headEq _ _)

def pairLeaf {q : Nat} (lt : q < 9) {i j a b : Nat}
    (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (r : Proof Δ (.eq (Facts.pt y (.numeral j)) (Facts.pt v (.numeral b))))
    (old : Proof Δ (Parametric.valid ByTable.testAt N p s log y (tagTerm q (pair (.numeral i) (.numeral j))) x c))
    (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (node (header (tagTerm q (pair (.numeral a) (.numeral b))) x v z) .zero .zero)) := by
  have left := Ledger.Slots.point l (leftField q _ (.numeral j)) (leftField q _ (.numeral b))
  have right := Ledger.Slots.point r (rightField q (.numeral i) _) (rightField q (.numeral a) _)
  have he := (headEq (Δ := Δ) (.numeral q) (pair (.numeral i) (.numeral j))).eqTrans
    (headEq (.numeral q) (pair (.numeral a) (.numeral b))).symmEq
  have src := Proof.conjLeft (Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.readPhysical old h)
  have h' := Physical.reindex left right src
  exact Physical.leaf lt (.conjIntro
    (.impIntro (.impElim (PRA.under _ (.conjLeft h')) ((PRA.under _ he).eqTrans assumeEq)))
    (.conjIntro
      (.impIntro (.impElim (PRA.under _ (.conjLeft (.conjRight h'))) ((PRA.under _ he).eqTrans assumeEq)))
      (.impIntro (.impElim (PRA.under _ (.conjRight (.conjRight h'))) ((PRA.under _ he).eqTrans assumeEq)))))

set_option maxHeartbeats 1500000 in
def rebuildAt {y v x c : Term n} (A : F) {σ τ : Nat → Nat} (ρ π : Nat → Num)
    (e : ObjectLift.Bindings Δ σ τ y v)
    (old : Proof Δ (Parametric.valid ByTable.testAt N p s log y (val (form (rewriteF A σ ρ))) x c))
    (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (NumericLift.rebuild (rewriteF A τ π) v x c)) := by
  cases A
  case eq i j =>
    exact castRoot (pairLit Δ 0 (τ i) (τ j)) (pairLeaf (by decide) (e.actual i) (e.actual j)
      (Parametric.relabel (.refl _) (pairLit Δ 0 (σ i) (σ j)) (.refl _) old) h)
  case mem i j =>
    exact castRoot (pairLit Δ 1 (τ i) (τ j)) (pairLeaf (by decide) (e.actual i) (e.actual j)
      (Parametric.relabel (.refl _) (pairLit Δ 1 (σ i) (σ j)) (.refl _) old) h)
  case prec i j =>
    exact castRoot (pairLit Δ 2 (τ i) (τ j)) (pairLeaf (by decide) (e.actual i) (e.actual j)
      (Parametric.relabel (.refl _) (pairLit Δ 2 (σ i) (σ j)) (.refl _) old) h)
  case roof i =>
    exact castRoot (Encode.tag 3 (numeralEquation Encode.args (τ i)))
      (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))
  case bank i =>
    exact castRoot (Encode.tag 4 (numeralEquation Encode.args (τ i)))
      (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))
  case row t i =>
    exact castRoot (Encode.tag 5 (Encode.join (ident (num (subTerm π t))) (numeralEquation Encode.args (τ i))))
      (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))
  case numEq a b =>
    exact castRoot (Encode.tag 6 (Encode.join (ident (num (subTerm π a))) (ident (num (subTerm π b)))))
      (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))
  case lt a b =>
    exact castRoot (Encode.tag 7 (Encode.join (ident (num (subTerm π a))) (ident (num (subTerm π b)))))
      (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))
  case neg A =>
    exact castRoot (Encode.tag 8 (ident (form (rewriteF A τ π))))
      (Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide)))
  case conj A B =>
    have src := NumericLift.pairEq (Δ := Δ) (rewriteF A σ ρ) (rewriteF B σ ρ)
    have dst := NumericLift.pairEq (Δ := Δ) (rewriteF A τ π) (rewriteF B τ π)
    have tree := Parametric.relabel (.refl _) src (.refl _) old
    have kids := Proof.conjRight (Parametric.split tree)
    have chk := split tree h
    have l := rebuildAt A ρ π e
      (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft chk)
    have r := rebuildAt B ρ π e
      (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight chk)
    exact castRoot dst (Physical.combine l r)
  case ex A =>
    have src := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up σ) ρ)))
    have dst := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up τ) π)))
    have tree := Parametric.relabel (.refl _) src (.refl _) old
    have kid := Parametric.object tree
    have sub := rebuildAt A ρ π (e.obj _) (.conjRight (.conjRight kid))
      (unpackObject tree h)
    exact castRoot dst (Physical.object sub)
  case exN A =>
    have src := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A σ (Aux.under ρ))))
    have dst := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A τ (Aux.under π))))
    have tree := Parametric.relabel (.refl _) src (.refl _) old
    have kid := Parametric.number tree
    have sub := rebuildAt A (Aux.under ρ) (Aux.under π) (e.num _) (.conjRight kid)
      (unpackNumber tree h)
    exact castRoot dst (Physical.number sub)
termination_by structural A

def objects (A : F) {σ τ : Nat → Nat} (e : ObjectLift.Bindings Δ σ τ y v)
    (old : Proof Δ (Parametric.valid ByTable.testAt N p s log y (val (form (A.rename σ))) x c))
    (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (NumericLift.rebuild (A.rename τ) v x c)) := by
  have r := rebuildAt  (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A Signed.Term.var Signed.Term.var e
  simp only [rewriteF,subN_id] at r
  exact r old h

end Seal.TableEdges
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
