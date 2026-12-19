import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossProgram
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

namespace Cross
namespace Answer
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
namespace Queue
open Left.Register (clock papers localData clauses)

def selectedMode (t : Term n) := Service.mode (note (Left.Register.selected t))

def selector : Program 2 := Inputs.Test.term (selectedMode (.var 1))

set_option linter.unusedSimpArgs false in
def selectEq (a t : Term n) :
    Proof Δ (.eq (.binary selector a t) (selectedMode t)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Path.binaryArgs a t) (selectedMode (.var 1))
  simp only [selectedMode,Service.mode,Left.Register.selected,Left.Register.clauses,
    selectedKey,note,noteAt,Cert.pointer,Cert.details,Inputs.pick,Exit.neg,
    Annotation.frame,Support.Check.which,Env.get,TreeScan.push,History.numberSubst,Cert.details,Exit.pos,Exit.branch,Term.subst_zero,Term.subst_one,tl,hd,pair,fst,snd,tagTerm,
    Term.subst_unary,Term.subst_binary,Term.subst_ternary,Term.numeral,Term.subst,
    Path.binaryArgs,Fin.cases_zero,Fin.cases_succ] at h
  exact h

def third : Program 2 := Program.pred.apply₁ (Program.pred.apply₁ (Program.pred.apply₁ selector))

def pick (three four five : Program 2) : Program 2 :=
  Program.ifZero.apply₃ third three (Program.ifZero.apply₃ (Program.pred.apply₁ third) four five)

def cut {d : Nat} (a : Term n) (test : Proof Δ (.eq (selectedMode t) (.numeral (d + 3)))) :
    Proof Δ (.eq (.binary third a t) (.numeral d)) := by
  let σ := Path.binaryArgs a t
  have h := (selectEq a t).eqTrans test
  have x := (unaryComp .pred selector σ h).eqTrans (predSucc (.numeral (d+2)))
  have y := (unaryComp .pred _ σ x).eqTrans (predSucc (.numeral (d+1)))
  exact (unaryComp .pred _ σ y).eqTrans (predSucc (.numeral d))

def pickThree (a : Term n) (three four five : Program 2)
    (test : Proof Δ (.eq (selectedMode t) (.numeral 3))) :
    Proof Δ (.eq (.binary (pick three four five) a t) (.binary three a t)) :=
  (ternaryComp .ifZero third three (Program.ifZero.apply₃ (Program.pred.apply₁ third) four five)
    (Path.binaryArgs a t) (cut (d := 0) a test) (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def pickLater {j : Nat} (a : Term n) (three four five : Program 2)
    (test : Proof Δ (.eq (selectedMode t) (.numeral (j + 4)))) :
    Proof Δ (.eq (.binary (pick three four five) a t)
      (.ternary .ifZero (.numeral j) (.binary four a t) (.binary five a t))) := by
  let σ := Path.binaryArgs a t
  have h := cut (d := j+1) a test
  have x := (unaryComp .pred third σ h).eqTrans (predSucc (.numeral j))
  have y := ternaryComp .ifZero _ four five σ x (.refl _) (.refl _)
  exact (ternaryComp .ifZero third three _ σ h (.refl _) y).eqTrans (succBranch _ _ _)

end Queue
end Answer
end Cross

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
