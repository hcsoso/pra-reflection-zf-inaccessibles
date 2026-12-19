import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyMode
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

open Collection.Service (modeCode)

def third : Program 3 :=
  Program.pred.apply₁ (Program.pred.apply₁ (Program.pred.apply₁ (modeCode.apply₁ queuePart)))

def onFour (yes no : Program 3) :=
  Program.ifZero.apply₃ third no (Program.ifZero.apply₃ (Program.pred.apply₁ third) yes no)

def reduce {d : Nat} (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral (d+3)))) :
    Proof Δ (.eq (.ternary third i (pair v q) g) (.numeral d)) := by
  let σ := Generate.triple i (pair v q) g
  have h := (unaryComp modeCode queuePart σ (queueEq (Δ := Δ) i g (.refl _))).eqTrans test
  have a := (unaryComp .pred _ σ h).eqTrans (predSucc (.numeral (d+2)))
  have b := (unaryComp .pred _ σ a).eqTrans (predSucc (.numeral (d+1)))
  exact (unaryComp .pred _ σ b).eqTrans (predSucc (.numeral d))

def low (yes no : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral 3))) :
    Proof Δ (.eq (.ternary (onFour yes no) i (pair v q) g) (.ternary no i (pair v q) g)) := by
  let σ := Generate.triple i (pair v q) g
  exact (ternaryComp .ifZero third no _ σ (reduce (d := 0) i v g test) (.refl _) (.refl _)).eqTrans
    (zeroBranch _ _)

def high {d : Nat} (yes no : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral (d+4)))) :
    Proof Δ (.eq (.ternary (onFour yes no) i (pair v q) g)
      (.ternary .ifZero (.numeral d) (.ternary yes i (pair v q) g) (.ternary no i (pair v q) g))) := by
  let σ := Generate.triple i (pair v q) g
  have h := reduce (d := d+1) i v g test
  have pred := (unaryComp .pred _ σ h).eqTrans (predSucc (.numeral d))
  have tail := ternaryComp .ifZero _ yes no σ pred (.refl _) (.refl _)
  exact (ternaryComp .ifZero third no _ σ h (.refl _) tail).eqTrans (succBranch _ _ _)

def selectFour (yes no : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral 4))) :
    Proof Δ (.eq (.ternary (onFour yes no) i (pair v q) g) (.ternary yes i (pair v q) g)) :=
  (high (d := 0) yes no i v g test).eqTrans (zeroBranch _ _)

def skipFive (yes no : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral 5))) :
    Proof Δ (.eq (.ternary (onFour yes no) i (pair v q) g) (.ternary no i (pair v q) g)) :=
  (high (d := 1) yes no i v g test).eqTrans (succBranch _ _ _)

def route (other : Program 3) := onFour Block.roofTicket other

def command (k : Nat) (other : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral 4))) :
    Proof Δ (.eq (.ternary (Call.minEmit k (route other)) i (pair v q) g)
      (Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero))) :=
  (Service.Least.Routing.skipTwo (d := 1) _ _ _ _ _ test).eqTrans
    ((selectFour _ _ _ _ _ test).eqTrans (Block.roofEq _ _ _ _))

end Ticket
end SetReply
end Replay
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
