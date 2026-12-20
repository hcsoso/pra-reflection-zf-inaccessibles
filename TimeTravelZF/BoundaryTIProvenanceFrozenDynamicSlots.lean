import TimeTravelZF.BoundaryTIProvenanceFrozenDynamicMobile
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
open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize renaming formula → dynCode

def dynamicNumbers {y v x c : Term n} (ps₁ ps₂ : List (Term n)) (d₁ d₂ : Nat) (A : F)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (old : Proof Δ (Parametric.valid op N p s log y (dynCode ps₁ d₁ A) x c))
    (h : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (DynamicLift.rebuild ps₂ d₂ A v x c)) := by
  have pt (i : Nat) : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral i))) :=
    mapTwo getDefault e (.refl _)
  cases A
  case eq i j => exact pairLeaf (q := 0) (by decide) (pt i) (pt j) old h
  case mem i j => exact pairLeaf (q := 1) (by decide) (pt i) (pt j) old h
  case prec i j => exact pairLeaf (q := 2) (by decide) (pt i) (pt j) old h
  case roof | bank | row | numEq | lt | neg =>
    exact Physical.leaf (by decide) (Physical.other (by decide) (by decide) (by decide))
  case conj A B =>
    have tree := old
    have kids := Proof.conjRight (Parametric.split tree)
    have chk := split tree h
    have l := dynamicNumbers ps₁ ps₂ d₁ d₂ A e
      (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft chk)
    have r := dynamicNumbers ps₁ ps₂ d₁ d₂ B e
      (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight chk)
    exact castRoot (.refl _) (Physical.combine l r)
  case ex A =>
    have tree := old
    have kid := Parametric.object tree
    have sub := dynamicNumbers ps₁ ps₂ d₁ d₂ A (NumericLift.extendObjects false _ e) (.conjRight (.conjRight kid))
      (unpackObject tree h)
    exact castRoot (.refl _) (Physical.object sub)
  case exN A =>
    have tree := old
    have kid := Parametric.number tree
    have sub := dynamicNumbers ps₁ ps₂ (d₁+1) (d₂+1) A (NumericLift.extendObjects true _ e) (.conjRight kid)
      (unpackNumber tree h)
    exact castRoot (.refl _) (Physical.number sub)
termination_by structural A
end LeastEdges

namespace LeastSlots
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent
open Ledger.Slots (castRoot point shiftBound pairLit rewriteF)
open Cert.Vault.Correspondence (agreement)
open NumericLift (castLink pairEq rebuild)
variable {op : Program 2}
open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize renaming formula → dynCode
def dynamicNumbers {y v x c : Term n} (ps₁ ps₂ : List (Term n)) (d₁ d₂ : Nat) (A : F)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (dynCode ps₁ d₁ A) (dynCode ps₂ d₂ A)))
    (old : Proof Δ (Parametric.valid op N p s log y (dynCode ps₁ d₁ A) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (DynamicLift.rebuild ps₂ d₂ A v x c)) := by
  have pt (i : Nat) : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral i))) :=
    mapTwo getDefault e (.refl _)
  cases A
  case eq i j =>
    exact castRoot (pairLit Δ 0 i j).symmEq (equal (pt i) (pt j)
      (Parametric.relabel (.refl _) (pairLit Δ 0 i j).symmEq (.refl _) old) h)
  case mem i j =>
    exact castRoot (pairLit Δ 1 i j).symmEq (member (pt i) (pt j)
      (Parametric.relabel (.refl _) (pairLit Δ 1 i j).symmEq (.refl _) old) h)
  case roof i =>
    have shape := (Encode.tag 3 (numeralEquation (Δ := Δ) Encode.args i)).symmEq
    exact castRoot shape (roof (pt i) (Parametric.relabel (.refl _) shape (.refl _) old) h)
  case bank i =>
    have shape := (Encode.tag 4 (numeralEquation (Δ := Δ) Encode.args i)).symmEq
    exact castRoot shape (bank (pt i) (Parametric.relabel (.refl _) shape (.refl _) old) h)
  case row t i =>
    have root := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Unary.readTree old h)))
    have hit := Proof.impElim (Proof.conjRight (Proof.conjRight root)) (headEq _ _)
    have moved := Subject.change ((mapTwo getDefault (.refl _) (rightField 5 _ _)).eqTrans (pt i))
      (.refl _) (tailEqOf (tailEqOf link)) hit
    exact TreeCheck.leaf (by decide) (.conjIntro (inactive (by decide)) <|
      .conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
        (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _
          (Subject.change (mapTwo getDefault (.refl _) (rightField 5 _ _).symmEq)
            (.refl _) (.refl _) moved))))))
  case prec | numEq | lt | neg =>
    exact TreeCheck.leaf (by decide)
      (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide))
  case conj A B =>
    have tree := old
    have kids := Proof.conjRight (Parametric.split tree)
    have chk := split tree h
    have nums := arithmeticPair link
    have l := dynamicNumbers ps₁ ps₂ d₁ d₂ A e (.conjLeft nums)
      (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft chk)
    have r := dynamicNumbers ps₁ ps₂ d₁ d₂ B e (.conjRight nums)
      (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight chk)
    exact castRoot (.refl _) (TreeCheck.combine l r)
  case ex A =>
    have tree := old
    have kid := Parametric.object tree
    have nums := arithmeticObject (lhs x) (lhs x) link
    have sub := dynamicNumbers ps₁ ps₂ d₁ d₂ A (NumericLift.extendObjects false _ e) nums (.conjRight (.conjRight kid))
      (unpackObject tree h)
    exact castRoot (.refl _) (TreeCheck.object sub)
  case exN A =>
    have tree := old
    have kid := Parametric.number tree
    have nums := Fusion.Form.openBoth (lhs x) link
    have sub := dynamicNumbers ps₁ ps₂ (d₁+1) (d₂+1) A (NumericLift.extendObjects true _ e) nums (.conjRight kid)
      (unpackNumber tree h)
    exact castRoot (.refl _) (TreeCheck.number sub)
termination_by structural A
end LeastSlots

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal