import TimeTravelZF.BoundaryTableNestedActivePair
import TimeTravelZF.TripAgreementScopedInsertion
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

open Support.Check.Origin (leftHole rightHole insMatrix)
open Support.Check (savedTag)
open Support.Check.Scope (oneArg bodyOf)

def bodyEq (w v c h : Term n) (m : Nat) :
    Proof Δ (.eq (bodyOf (triggerFrame m w v c h)) c) :=
  (mapOne .rightCode (mapOne .pred (savedKind _ _ _ _))).eqTrans (tailEq _ _)

def leftEq (eq : Proof Δ (.eq a b)) : Proof Δ (.eq (leftHole a) (leftHole b)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapOne (TriggerKeys.matrix TriggerKeys.keepFirst) eq))))

def rightEq (eq : Proof Δ (.eq a b)) : Proof Δ (.eq (rightHole a) (rightHole b)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (mapOne (TriggerKeys.matrix TriggerKeys.keepFirst) eq) (.refl _)))))

def leftWidth (h : Term n) (fit : Proof Δ (oneArg v (Env.obj w) c)) :
    Proof Δ (DiagonalRead.accepts (size (Env.obj (triggerFrame 3 w v c h))) (leftHole c)) := by
  have sc := Support.Check.Scope.build w h 3 (Support.Check.Scope.leftForm fit)
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have one := Proof.impElim (.conjLeft (.conjRight form)) (savedTag _ _ _ _ _)
  have mat := ObjectWalk.Scoped.insPresentation sc one
  have A := ObjectWalk.Scoped.firstMember sc
  exact (mapTwo DiagonalRead.widthTest (.refl _) (leftEq (bodyEq w v c h 3)).symmEq).eqTrans
    (DiagonalRead.compile (A.join mat.neg).bind)

def rightWidth (h : Term n) (fit : Proof Δ (oneArg v (Env.obj w) c)) :
    Proof Δ (DiagonalRead.accepts (size (Env.obj (triggerFrame 4 w v c h))) (rightHole c)) := by
  have sc := Support.Check.Scope.build w h 4 (Support.Check.Scope.rightForm fit)
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have one := Proof.impElim (.conjLeft (.conjRight (.conjRight form))) (savedTag _ _ _ _ _)
  have mat := ObjectWalk.Scoped.insPresentation sc one
  have A := ObjectWalk.Scoped.firstMember sc
  have cmp := DiagonalRead.read (DiagonalRead.compile (A.join (mat.join A.neg)).bind)
  exact (mapTwo DiagonalRead.widthTest (.refl _) (rightEq (bodyEq w v c h 4)).symmEq).eqTrans
    (DiagonalRead.write (ObjectWalk.Scoped.retag cmp))

def budget (N c : Term n) :=
  Formula.conj (Internal.lower N (.unary .succ (.unary .succ (required (leftHole c)))))
    (.conj (Internal.lower N (.unary .succ (.unary .succ (required (rightHole c)))))
      (Internal.lower N (Support.Check.Origin.charge c)))

def pricesOf (paid : Proof Δ (budget N c)) : Proof Δ (prices N c) :=
  .conjIntro (withinPrev (.conjLeft paid)) (.conjIntro (withinPrev (.conjLeft (.conjRight paid)))
    (.conjRight (.conjRight paid)))

def space (pin₀ : Proof Δ (.eq (Command.pointer src.board) .zero))
    (fit : Proof Δ (oneArg (width k src.board) (Env.obj w) c))
    (paid : Proof Δ (budget N c)) :
    Proof Δ (room k N w c src) :=
  .conjIntro pin₀ (.conjIntro (leftWidth _ fit) (.conjIntro (rightWidth _ fit)
    (.conjIntro (.conjLeft paid) (.conjLeft (.conjRight paid)))))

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
