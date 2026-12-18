import TimeTravelZF.BoundaryTableNestedServiceLaws
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Transfer

namespace Dest
open Cert.Vault.Special.Mixed (item guarded selectLive selectZero extract)
variable {gate : Program 1}

/-- The gate sees the entire immutable row, including the original
formula, frame, saved page and ordered dependencies. -/
def inspect (gate : Program 1) : Program 2 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let item : Program 2 := .proj 0
  let id := L (R (R item))
  let last := R (R (R id))
  ifZero.apply₃ (L last)
    (ifZero.apply₃ (L (R last)) (.zero 2) (gate.apply₁ item))
    (constNat 2 1)

def sites (gate : Program 1) (log : Term n) := Entries.allAt (inspect gate) log .zero

def checkEq (gate : Program 1) (idx f j v pc l w u ctx xs a refs : Term n) :
    let x := item idx f j v pc l w u ctx xs a refs
    Proof Δ (.eq (.binary (inspect gate) x .zero)
      (.ternary .ifZero l (.ternary .ifZero (fst w) .zero (.unary gate x))
        .one)) := by
  let x := item idx f j v pc l w u ctx xs a refs
  let ys : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have y := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys y).eqTrans (pairFields.right _ _)
  have id := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys id).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  have addr := (unaryComp .leftCode _ ys p3).eqTrans (pairFields.left _ _)
  have fr := (unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _)
  exact ternaryComp .ifZero _ _ _ ys addr
    (ternaryComp .ifZero _ _ _ ys (unaryComp .leftCode _ ys fr)
      (.equation (.zero ys)) (unaryComp gate _ ys data))
    (oneEq _)


def empty (gate : Program 1) : Proof Δ (sites gate .zero) := Entries.nil _ _

def pushOrdinary (old : Proof Δ (sites gate log)) (r : Term n)
    (nz : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (sites gate (Travel.snoc log (Links.target t r))) :=
  Entries.append old ((checkEq _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (selectLive _ _ nz))

def pushService (old : Proof Δ (sites gate log)) (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (dest : Proof Δ (guarded gate (Annotation.frame t) (Links.target t r))) :
    Proof Δ (sites gate (Travel.snoc log (Links.target t r))) :=
  Entries.append old ((checkEq _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((selectZero _ _ zero).eqTrans ((selectLive _ _ (.conjLeft dest)).eqTrans (.conjRight dest))))

def fetch (old : Proof Δ (sites gate log)) (hit : Proof Δ (pointsTo log bound f t r))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) :
    Proof Δ (guarded gate (Annotation.frame t) (Links.target t r)) := by
  have read := Entries.get old (Proof.conjLeft (Proof.conjRight hit))
  have h := (checkEq gate (Links.number r) (sourceF r) (Annotation.origin t) (Annotation.pivot t)
    (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t)
    (Links.context r) (Annotation.deps t) (Links.notes r) (children r)).symmEq.eqTrans read
  exact extract ((selectZero _ _ zero).symmEq.eqTrans h)

def cut (old : Proof Δ (sites gate log)) (pc w xs ann kids : Term n)
    (proof : Proof Δ (TreeScan.provesAt scanner l (TreeScan.push f ctx))) :
    Proof Δ (sites gate (extendedLog k driver g i pc f l log w xs ctx ann kids)) := by
  let t := newNote k driver g i pc l w xs
  have start := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))
  have tail := Annotation.tail (Annotation.tail (Annotation.tail start))
  have frame := Annotation.tail (Annotation.tail (Annotation.tail tail))
  have eq := Annotation.head frame
  refine pushOrdinary old (reference log f ctx ann kids) (.impIntro ?_)
  exact .impElim (PRA.under _ (Cert.Vault.Special.checked proof))
    ((PRA.under _ eq.symmEq).eqTrans assumeEq)

def cutStep (old : Proof Δ (state k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (safe : Proof Δ (sites gate log)) (en : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    let d := driverCode k init rest decide
    let g := SourceBudget.input k p
    let L := extendedLog k d g i pc (TreeScan.argument x) (lhs x) log w xs ctx .zero .zero
    Proof Δ (.conj (atRight k init rest decide scanner p i table pc x log w xs ctx cs shelf)
      (sites gate L)) := by
  have facts := cutElim (rule := scanner) (x := x) (g := ctx) (.conjLeft en) (.conjRight en)
  exact .conjIntro (enterRight old en) (cut safe _ _ _ _ _ (.conjLeft (.conjRight facts)))

def delivered (gate : Program 1) (z : Term n) :=
  guarded gate (Annotation.frame (note z)) (Links.target (note z) (refAt (fst z)))

def readDelivery (old : Proof Δ (sites gate log))
    (done : Proof Δ (deliveredAt k init rest decide scanner p i table log ctx cs f shelf x)) :
    Proof Δ (delivered gate (selectedKey ctx cs f)) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight done))
  exact fetch old (.conjLeft data) (.conjLeft (.conjRight data))

end Dest

end Transfer

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
