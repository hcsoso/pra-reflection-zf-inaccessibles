import TimeTravelZF.BoundaryTableNestedLinkedCollectRequest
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
variable {dst : Row n}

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

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Prepare

/-- The two set instructions share the raw branch. -/
def instruction (q : Term n) := WidthScan.opcode (snd (fst (snd q)))

def route (g reg q : Term n) :=
  Path.pick (Commute.delta (fst q) (.numeral 4))
    (Path.pick (Commute.delta (instruction q) (.numeral 18))
      (.ternary program g reg q) (Path.pick (Commute.delta (instruction q) (.numeral 19))
        (.ternary CollectRequest.program g reg q) q)) q

def router : Program 3 := Test.term (route (.var 0) (.var 1) (.var 2))

def compute (g reg q : Term n) :
    Proof Δ (.eq (.ternary router g reg q) (route g reg q)) := by
  let σ := Generate.triple g reg q
  have e := Test.termEq (Δ := Δ) σ (route (.var 0) (.var 1) (.var 2))
  simp only [route,Path.pick,Commute.delta,instruction,WidthScan.opcode,TreeScan.instr,
    TreeScan.fields,hd,fst,snd,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    substNum,Term.subst] at e
  exact e

def untouched {j : Nat} (ne : j+1 ≠ 4) (g reg y : Term n) :
    Proof Δ (.eq (.ternary router g reg (tagged j y)) (tagged j y)) := by
  have head : Proof Δ (.eq (fst (tagged j y)) (.numeral (j+1))) := pairFields.left _ _
  have missTag : Proof Δ (Formula.eq (fst (tagged j y)) (.numeral 4)).neg :=
    .impIntro (.impElim (Anchor.distinct _ _ ne) ((PRA.under _ head).symmEq.eqTrans assumeEq))
  exact (compute _ _ _).eqTrans (Path.no missTag _ _)

def inspect (g reg pc x w ctx xs cs log shelf : Term n) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary router g reg q)
      (Path.pick (Commute.delta (WidthScan.opcode x) (.numeral 18))
        (.ternary program g reg q) (Path.pick (Commute.delta (WidthScan.opcode x) (.numeral 19))
          (.ternary CollectRequest.program g reg q) q))) := by
  let q := Decode.branch pc x w ctx xs cs log shelf
  have r : Proof Δ (.eq (snd q)
      (pair (pair pc x) (pair w (pair (pair ctx xs) (pair cs (pair log shelf)))))) :=
    pairFields.right _ _
  have word := (mapOne .rightCode ((mapOne .leftCode r).eqTrans (pairFields.left _ _))).eqTrans
    (pairFields.right _ _)
  have op : Proof Δ (.eq (instruction q) (WidthScan.opcode x)) :=
    mapOne .leftCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred word)))))
  have tag : Proof Δ (.eq (fst q) (.numeral 4)) := pairFields.left _ _
  exact (compute _ _ _).eqTrans ((Path.yes tag _ _).eqTrans
    (mapThree .ifZero (mapTwo .add (mapTwo .sub op (.refl _)) (mapTwo .sub (.refl _) op))
      (.refl _) (mapThree .ifZero (mapTwo .add (mapTwo .sub op (.refl _)) (mapTwo .sub (.refl _) op))
        (.refl _) (.refl _))))

def pass (g reg pc w xs cs log shelf : Term n)
    (ne : Proof Δ (WidthScan.atom 18 x).neg) (nc : Proof Δ (WidthScan.atom 19 x).neg) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary router g reg q) q) :=
  (inspect _ _ _ _ _ _ _ _ _ _).eqTrans ((Path.no ne _ _).eqTrans (Path.no nc _ _))

def lower (g reg pc w xs cs log shelf : Term n)
    (en : Proof Δ (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)) :
    let q := Schedule.choose pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary router g reg q) (.ternary program g reg q)) := by
  have cell := Proof.conjLeft (Leaf.elim en)
  have key := mapOne .leftCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred cell)))
  have tag : Proof Δ (WidthScan.atom 18 x) :=
    (mapOne .leftCode (mapOne .pred key)).eqTrans (WidthScan.tag _ _ _ _ _ _)
  have r := raw pc w xs cs log shelf en
  exact (mapThree router (.refl _) (.refl _) r).eqTrans
    ((inspect _ _ _ _ _ _ _ _ _ _).eqTrans ((Path.yes tag _ _).eqTrans
      (mapThree program (.refl _) (.refl _) r.symmEq)))

def lowerCollect (g reg pc w xs cs log shelf : Term n)
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (.eq (.ternary router g reg (Schedule.choose pc x w ctx xs cs log shelf))
      (CollectRequest.assemble g reg pc x w ctx cs log shelf)) := by
  have cell := Proof.conjLeft (Leaf.elim (j := 19) (keys := [Lowering.fixed 8 TriggerKeys.collectKey]) en)
  have key := mapOne .leftCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred cell)))
  have tag : Proof Δ (WidthScan.atom 19 x) :=
    (mapOne .leftCode (mapOne .pred key)).eqTrans (WidthScan.tag _ _ _ _ _ _)
  have ne : Proof Δ (WidthScan.atom 18 x).neg :=
    .impIntro (.impElim (Anchor.distinct 19 18 (by decide)) ((PRA.under _ tag).symmEq.eqTrans assumeEq))
  have r := CollectRequest.raw pc w xs cs log shelf en
  exact (mapThree router (.refl _) (.refl _) r).eqTrans
    ((inspect _ _ _ _ _ _ _ _ _ _).eqTrans ((Path.no ne _ _).eqTrans ((Path.yes tag _ _).eqTrans
      ((mapThree CollectRequest.program (.refl _) (.refl _) r.symmEq).eqTrans
        (CollectRequest.equation _ _ _ _ _ _ _ _ en)))))

end Prepare

end Selected

end Source

end Edges

end Active

end Labels

end Controller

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
