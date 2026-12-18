import TimeTravelZF.BoundaryTableNestedLinkedBookCollectArithmeticReturn
import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumReceive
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

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace ArithmeticReturn
open Minimum.Reply (indexOf)
open Shelf (liveTree returnedTree)
open Nested.Right.ArithmeticCopy (read)
variable {ρ : Program 2}

def smaller (A : Aux.F)
    (row : Proof Δ (Minimum.Gate.matchesRow A f (Annotation.frame t) ctx))
    (tree : Proof Δ (Parametric.valid ρ N p s log (ProofTree.Context.resume t) f x c))
    (ok : Proof Δ (Deep.ok c)) :
    Proof Δ (Internal.lower (indexOf (Annotation.frame t)) (.unary .succ (lhs x))) := by
  have src := Parametric.relabel (.refl _) (Proof.conjLeft row) (.refl _) tree
  have pair := Proof.conjRight (Parametric.number src)
  have e := NumericLift.pairEq (Δ := Δ) (.lt (.var 0) (.var 1)) (A.substN (Aux.under Aux.nextVar))
  have body := Parametric.relabel (.refl _) e (.refl _) pair
  have kids := Proof.conjRight (Parametric.split body)
  have left := Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (Proof.conjLeft kids)
  have top := Nested.Right.ArithmeticCopy.read src ok
  have middle := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight top))) (headEq _ _)
  have test := Nested.Right.ArithmeticCopy.read body middle
  have sub := Proof.impElim (Proof.conjLeft (Proof.conjRight test)) (headEq _ _)
  have fact := Proof.conjLeft (Nested.Right.ArithmeticCopy.read left (Proof.conjLeft sub))
  let w := Annotation.frame t
  let y := Minimum.frame (Minimum.Reply.base w) (indexOf w)
  have old := Proof.conjRight (ProofTree.Context.branchEnv (Δ := Δ) (counter t) w)
  have new := Proof.conjRight (Minimum.Reply.owner A row)
  have num := (Proof.conjRight (Env.extendEq (Δ := Δ) true (ProofTree.Context.resume t) (lhs x))).eqTrans
    ((mapTwo .nodeCode (.refl (lhs x)) (old.eqTrans new.symmEq)).eqTrans
      (Proof.conjRight (Env.extendEq true y (lhs x))).symmEq)
  exact Minimum.ltPair (w := Minimum.Reply.base w) (i := lhs x) (j := indexOf w)
    (Proof.conjLeft (Truth.reframe num fact))

def earlier (A : Aux.F)
    (row : Proof Δ (Minimum.Gate.matchesRow A f (Annotation.frame t) ctx))
    (tree : Proof Δ (Parametric.valid ρ N p s log (ProofTree.Context.resume t) f x c))
    (ok : Proof Δ (Deep.ok c)) :
    Proof Δ (Travel.slot ctx (.unary .succ (lhs x)) (Exit.neg (Minimum.trial A (lhs x)))) :=
  (mapTwo Lists.lookup (Proof.conjRight (Proof.conjRight (Proof.conjRight row))) (.refl _)).eqTrans
    (Minimum.entrySlot A (smaller A row tree ok))

def strict (list : List Aux.F) {Γ : List (Formula n)}
    (row : Proof Γ (Transfer.Dest.minimum t r list))
    (tree : Proof Γ (Parametric.valid ρ N p s log (ProofTree.Context.resume t) (sourceF r) x c))
    (ok : Proof Γ (Deep.ok c)) :
    Proof Γ (Internal.lower (indexOf (Annotation.frame t)) (.unary .succ (lhs x))) := by
  match list with
  | [] => exact .absurd row
  | A :: tail =>
    refine casesOf (P := Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r))
      (Q := Transfer.Dest.minimum t r tail) row ?_ ?_
    · exact smaller A (ctx := Links.context r) (.logical (.premise .zero)) (PRA.under _ tree) (PRA.under _ ok)
    · exact strict tail (.logical (.premise .zero)) (PRA.under _ tree) (PRA.under _ ok)

end ArithmeticReturn

end Collection

end Book

end Tail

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
