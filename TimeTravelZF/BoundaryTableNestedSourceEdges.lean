import TimeTravelZF.BoundaryTableNestedInsertRun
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

/-- Both companion checks must inspect the tree selected by the nested
shelf. Its stamp identifies the formula, payload and actual owner. -/
def physical (tree : Proof Δ (archived k N table p b log bound y f x c))
    (guard : Proof Δ (Ledger.Physical.ok (snapshot k p b) c)) :
    Proof Δ (Ledger.Physical.atFrame (snapshot k p b) y f) := by
  let s := snapshot k p b
  have e := (mapTwo (paramCourse Ledger.Physical.step) (Proof.conjLeft tree).symmEq (.refl s)).eqTrans guard
  have root := (Ledger.Physical.equation _ _ _ _ _ _ _).symmEq.eqTrans e
  have h := (Inputs.Test.correct _ Ledger.Physical.free).take root
  rw [Ledger.Physical.inst] at h
  exact .conjLeft h

def facts (tree : Proof Δ (archived k N table p b log bound y f x c))
    (guard : Proof Δ (TreeCheck.ok labels (snapshot k p b) c)) :
    Proof Δ (Ledger.Facts.entry labels (snapshot k p b) y f x) := by
  let s := snapshot k p b
  have e := (mapTwo (paramCourse TreeCheck.step) (Proof.conjLeft tree).symmEq (.refl (pair labels s))).eqTrans guard
  have root := (TreeCheck.equation _ _ _ _ _ _ _ _).symmEq.eqTrans e
  have h := (Inputs.Test.correct _ TreeCheck.free).take root
  rw [TreeCheck.inst] at h
  exact .conjLeft h

def order (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (good : Proof Δ (Ledger.Physical.aligned (snapshot k p b) ctx xs cs))
    (hit : Proof Δ (mem ctx (joinCode 2 j l))) :
    Proof Δ (boundedEdge (snapshot k p b) (pt w j) (pt w l)) := by
  have data := Shelf.select old hit
  have root := physical (.conjLeft data) (Ledger.Physical.select good hit)
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have edge := Proof.impElim (Proof.conjRight (Proof.conjRight root)) (headEq _ _)
  exact Paste.reindex (mapTwo getDefault eq (ProofTree.leftField 2 _ _))
    (mapTwo getDefault eq (ProofTree.rightField 2 _ _)) edge

def ceiling (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (good : Proof Δ (TreeCheck.aligned labels (snapshot k p b) ctx xs cs))
    (hit : Proof Δ (mem ctx (tagTerm 3 l))) :
    Proof Δ (Ledger.Facts.ceiling (snapshot k p b) (pt w l)) := by
  have data := Shelf.select old hit
  have root := facts (.conjLeft data) (TreeCheck.select good hit)
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight root))) (headEq _ _)
  have addr := mapTwo getDefault eq (tailEq (.numeral 3) l)
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ addr) (.conjLeft h))
    ((Proof.conjLeft (Ledger.reflex _ addr)).symmEq.eqTrans (.conjRight h))

def roof (hx : Proof Δ (inBoard k b x))
    (top : Proof Δ (Ledger.Facts.ceiling (snapshot k p b) x)) :
    Proof Δ (.eq (.binary (Machine.roof k) (debit b) x) .one) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · let P := Internal.lower x (.numeral k)
    have hit := Merge.actualSlot (PRA.under P hx) assumeEq
    have addr := (Projection.pointOf (Prefix.Check.dotsEq (archive k p) k b) (PRA.under P hx)).eqTrans
      (Projection.hasDot hit)
    have flag := (mapOne .leftCode addr).symmEq.eqTrans (PRA.under P (Proof.conjRight top))
    let ys : Fin 2 → Term n := Fin.cases (debit b) (Fin.cases x Fin.elim0)
    let test := Machine.ltP (.proj 1 : Program 2) (constNat 2 k)
    have raw := (unaryComp .pred (Machine.ordinary k) ys (Frame.debitSlot hit)).eqTrans (predSucc _)
    have fld := (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys raw)).eqTrans flag
    refine Orient.split (.eq (.app test ys) .one) ?_ ?_
    · exact Orient.selectYes assumeEq (numeralEquation ys 1)
    · exact Orient.selectNo (.logical (.premise .zero)) (PRA.under _ fld)
  · exact roofAt _ (PairRange.strictBound assumeEq)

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
