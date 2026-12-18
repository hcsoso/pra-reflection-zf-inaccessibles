import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastLift
import TimeTravelZF.BoundaryTableLiftEdges
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSubstitution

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

namespace LeastEdges
variable {op : Program 2}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
open TimeTravelZF.Inaccessible.Deduction.Permanent
open Seal.Edges (castRoot)
open Ledger.Slots (rewriteF pairLit)
variable {tape bound : Term n}

def split (tree : Proof Δ (Parametric.valid op N p s log y (tagTerm 9 f) x c)) (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (.conj (Physical.ok s (lhs c)) (Physical.ok s (rhs c))) :=
  .impElim (.conjLeft (.conjRight (Head.read tree h))) (headEq _ _)

def unpackObject (tree : Proof Δ (Parametric.valid op N p s log y (tagTerm 10 f) x c)) (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (Head.read tree h)))) (headEq _ _)

def unpackNumber (tree : Proof Δ (Parametric.valid op N p s log y (tagTerm 11 f) x c)) (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (Head.read tree h)))) (headEq _ _)

def pairLeaf {q : Nat} (lt : q < 9) {i j a b : Nat}
    (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (r : Proof Δ (.eq (Facts.pt y (.numeral j)) (Facts.pt v (.numeral b))))
    (old : Proof Δ (Parametric.valid op N p s log y (tagTerm q (pair (.numeral i) (.numeral j))) x c))
    (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (node (header (tagTerm q (pair (.numeral a) (.numeral b))) x v z) .zero .zero)) := by
  have left := Ledger.Slots.point l (leftField q _ (.numeral j)) (leftField q _ (.numeral b))
  have right := Ledger.Slots.point r (rightField q (.numeral i) _) (rightField q (.numeral a) _)
  have he := (headEq (Δ := Δ) (.numeral q) (pair (.numeral i) (.numeral j))).eqTrans
    (headEq (.numeral q) (pair (.numeral a) (.numeral b))).symmEq
  have src := Proof.conjLeft (Head.read old h)
  have h' := Physical.reindex left right src
  exact Physical.leaf lt (.conjIntro
    (.impIntro (.impElim (PRA.under _ (.conjLeft h')) ((PRA.under _ he).eqTrans assumeEq)))
    (.conjIntro
      (.impIntro (.impElim (PRA.under _ (.conjLeft (.conjRight h'))) ((PRA.under _ he).eqTrans assumeEq)))
      (.impIntro (.impElim (PRA.under _ (.conjRight (.conjRight h'))) ((PRA.under _ he).eqTrans assumeEq)))))

set_option maxHeartbeats 1500000 in
def rebuildAt {y v x c : Term n} (A : F) {σ τ : Nat → Nat} (ρ π : Nat → Num)
    (e : ObjectLift.Bindings Δ σ τ y v)
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (rewriteF A σ ρ))) x c))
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

def numbers (A : F) (ρ π : Nat → Num) (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (A.substN ρ))) x c))
    (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (NumericLift.rebuild (A.substN π) v x c)) := by
  have bind : ObjectLift.Bindings Δ id id y v :=
    ⟨fun _ => mapTwo getDefault e (.refl _),fun _ => mapTwo getDefault
      (mapTwo (Lists.transform (.proj 1)) e (.refl .one)) (.refl _)⟩
  have r := rebuildAt (op := op) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A ρ π bind
  simp only [rewriteF,ObjectLift.identity] at r
  exact r old h
end LeastEdges

namespace LeastSlots
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent
open Ledger.Slots (castRoot point shiftBound pairLit rewriteF)
open Cert.Vault.Correspondence (agreement)
open NumericLift (castLink pairEq rebuild)
variable {op : Program 2}
section
variable {i j a b : Nat}

def equal (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (r : Proof Δ (.eq (Facts.pt y (.numeral j)) (Facts.pt v (.numeral b))))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (.eq i j))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.eq a b) v x c)) := by
  have tree := Parametric.relabel (.refl _) (pairLit Δ 0 i j) (.refl _) old
  have root := Proof.conjLeft (Unary.readTree tree h)
  have src := Proof.impElim (Proof.conjLeft root) (headEq _ _)
  have e := Facts.changeEq ((mapTwo getDefault (.refl _) (leftField 0 _ _)).eqTrans l)
    ((mapTwo getDefault (.refl _) (rightField 0 _ _)).eqTrans r) src
  exact castRoot (pairLit Δ 0 a b) (TreeCheck.leaf (by decide) (Facts.eqEntry _ e))

def member (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (r : Proof Δ (.eq (Facts.pt y (.numeral j)) (Facts.pt v (.numeral b))))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (.mem i j))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.mem a b) v x c)) := by
  have tree := Parametric.relabel (.refl _) (pairLit Δ 1 i j) (.refl _) old
  have root := Proof.conjRight (Proof.conjLeft (Unary.readTree tree h))
  have src := Proof.impElim (Proof.conjLeft root) (headEq _ _)
  have dst := (mapTwo getDefault (.refl (Env.obj y)) (rightField 1 (.numeral i) (.numeral j))).eqTrans r
  have e := Facts.changeMember ((mapTwo getDefault (.refl _) (leftField 1 _ _)).eqTrans l)
    dst (Proof.conjRight src)
  exact castRoot (pairLit Δ 1 a b) (TreeCheck.leaf (by decide)
    (memberEntry (shiftBound dst (.conjLeft src)) e))

def roof (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (.roof i))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.roof a) v x c)) := by
  have tree := Parametric.relabel (.refl _) (Encode.tag 3 (numeralEquation Encode.args i)) (.refl _) old
  have root := Proof.conjRight (Proof.conjLeft (Unary.readTree tree h))
  have src := Proof.impElim (Proof.conjLeft (Proof.conjRight root)) (headEq _ _)
  have d := Ledger.Slots.point l (tailEq (.numeral 3) _) (tailEq (.numeral 3) _)
  exact castRoot (Encode.tag 3 (numeralEquation Encode.args a)) (TreeCheck.leaf (by decide)
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ (.conjIntro (shiftBound d (.conjLeft src))
        ((Proof.conjLeft (reflex s d)).symmEq.eqTrans (.conjRight src)))))
        (.conjIntro (inactive (by decide)) (inactive (by decide)))))))

def bank (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (.bank i))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.bank a) v x c)) := by
  have tree := Parametric.relabel (.refl _) (Encode.tag 4 (numeralEquation Encode.args i)) (.refl _) old
  have root := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Unary.readTree tree h)))
  have src := Proof.impElim (Proof.conjLeft (Proof.conjRight root)) (headEq _ _)
  have d := Ledger.Slots.point l (tailEq (.numeral 4) _) (tailEq (.numeral 4) _)
  exact castRoot (Encode.tag 4 (numeralEquation Encode.args a)) (TreeCheck.leaf (by decide)
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.conjIntro (.impIntro (PRA.under _
        (.conjIntro (shiftBound d (.conjLeft src)) (moveTag (reflex s d) (.conjRight src)))))
        (inactive (by decide)))))))

def row {t u : Num} (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (link : Proof Δ (agreement y v (val (form (.row t i))) (val (form (.row u a)))))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (.row t i))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.row u a) v x c)) := by
  have src := Encode.tag 5 (Encode.join (Encode.ident (Δ := Δ) (num t)) (numeralEquation Encode.args i))
  have dst := Encode.tag 5 (Encode.join (Encode.ident (Δ := Δ) (num u)) (numeralEquation Encode.args a))
  have tree := Parametric.relabel (.refl _) src (.refl _) old
  have root := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Unary.readTree tree h)))
  have hit := Proof.impElim (Proof.conjRight (Proof.conjRight root)) (headEq _ _)
  have k := (tailEqOf (tailEqOf (NumericLift.castLink src dst link))).eqTrans (Facts.closeRow _ _ u)
  have e := Subject.change ((mapTwo getDefault (.refl _) (rightField 5 _ _)).eqTrans l) (.refl _) k hit
  exact castRoot dst (TreeCheck.leaf (by decide) (Facts.rowAt (a := u) (.refl _) e))
end
def split (tree : Proof Δ (Parametric.valid op N p s log y (tagTerm 9 f) x c)) (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (.conj (TreeCheck.ok labels s (lhs c)) (TreeCheck.ok labels s (rhs c))) :=
  .impElim (.conjLeft (.conjRight (Unary.readTree tree h))) (headEq _ _)

def unpackObject (tree : Proof Δ (Parametric.valid op N p s log y (tagTerm 10 f) x c)) (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (Unary.readTree tree h)))) (headEq _ _)

def unpackNumber (tree : Proof Δ (Parametric.valid op N p s log y (tagTerm 11 f) x c)) (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (Unary.readTree tree h)))) (headEq _ _)

set_option maxHeartbeats 1500000 in
def rebuildAt {y v x c : Term n} (A : F) {σ τ : Nat → Nat} (ρ π : Nat → Num)
    (e : ObjectLift.Bindings Δ σ τ y v)
    (link : Proof Δ (agreement y v (val (form (rewriteF A σ ρ))) (val (form (rewriteF A τ π)))))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (rewriteF A σ ρ))) x c))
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
    have tree := Parametric.relabel (.refl _) src (.refl _) old
    have kids := Proof.conjRight (Parametric.split tree)
    have chk := split tree h
    have nums := arithmeticPair (castLink src dst link)
    have l := rebuildAt A ρ π e (.conjLeft nums)
      (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft chk)
    have r := rebuildAt B ρ π e (.conjRight nums)
      (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight chk)
    exact castRoot dst (TreeCheck.combine l r)
  case ex A =>
    have src := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up σ) ρ)))
    have dst := Encode.tag 10 (ident (Δ := Δ) (form (rewriteF A (ZF.up τ) π)))
    have tree := Parametric.relabel (.refl _) src (.refl _) old
    have kid := Parametric.object tree
    have nums := arithmeticObject (lhs x) (lhs x) (castLink src dst link)
    have sub := rebuildAt A ρ π (e.obj _) nums (.conjRight (.conjRight kid))
      (unpackObject tree h)
    exact castRoot dst (TreeCheck.object sub)
  case exN A =>
    have src := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A σ (Aux.under ρ))))
    have dst := Encode.tag 11 (ident (Δ := Δ) (form (rewriteF A τ (Aux.under π))))
    have tree := Parametric.relabel (.refl _) src (.refl _) old
    have kid := Parametric.number tree
    have nums := Fusion.Form.openBoth (lhs x) (castLink src dst link)
    have sub := rebuildAt A (Aux.under ρ) (Aux.under π) (e.num _) nums (.conjRight kid)
      (unpackNumber tree h)
    exact castRoot dst (TreeCheck.number sub)
termination_by structural A

def numbers (A : F) (ρ π : Nat → Num) (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form (A.substN ρ))) (val (form (A.substN π)))))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (A.substN ρ))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (A.substN π) v x c)) := by
  have bind : ObjectLift.Bindings Δ id id y v :=
    ⟨fun _ => mapTwo getDefault e (.refl _),fun _ => mapTwo getDefault
      (mapTwo (Lists.transform (.proj 1)) e (.refl .one)) (.refl _)⟩
  have r := rebuildAt (op := op) (labels := labels) (N := N) (p := p) (s := s) (log := log) (x := x)
    (c := c) A ρ π bind
  simp only [rewriteF,ObjectLift.identity] at r
  exact r link old h
end LeastSlots

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
