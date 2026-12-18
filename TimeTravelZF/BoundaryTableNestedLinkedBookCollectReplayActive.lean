import TimeTravelZF.BoundaryTableNestedLinkedBookCollectSiteProgress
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
variable {next : Term n}

/-- The selected command is a function of the branch. Keep just the branch
and labels in the replay register, so no existential state occurs in induction. -/
def active (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let next := Term.unary Schedule.selectCode (Decode.branch pc x w ctx xs cs log shelf)
  Formula.conj (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a i table log shelf labels)
    (.conj (localSite k scanner a table pc x w ctx src)
    (.conj (Shelf.valid k (header g).budget table src.log src.board log (size log) w ctx xs cs)
    (.conj (current k init rest decide a i labels log shelf)
    (.conj (Tail.checks labels (snapshot k src.log src.board) ctx xs cs)
    (.conj (.eq (Block.queued k init rest decide g i) (.ternary Prepare.router g (Batch.Mixed.reg k pol g i) next))
      (ArithmeticReturn.checks log shelf ctx xs cs))))))

def enter
    (old : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (deep : Proof Δ (ArithmeticReturn.checks log shelf ctx xs cs)) :
    Proof Δ (active k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have ready := Proof.conjLeft old
  have data := Proof.conjRight ready
  have rows := Proof.conjRight data
  have state := Proof.conjRight old
  have tail := Proof.conjRight state
  have eq := (Proof.conjRight rows).eqTrans (Schedule.selectEq _ _ _ _ _ _ _ _).symmEq
  exact .conjIntro (.conjLeft ready) (.conjIntro (.conjLeft data)
    (.conjIntro (.conjLeft rows) (.conjIntro (.conjLeft state)
      (.conjIntro (.conjLeft tail) (.conjIntro ((Proof.conjRight tail).eqTrans
        (mapThree Prepare.router (.refl _) (.refl _) eq)) deep)))))

def recover
    (ok : Proof Δ (active k init rest decide scanner a i table pc x log labels w shelf ctx xs cs)) :
    let next := Term.unary Schedule.selectCode (Decode.branch pc x w ctx xs cs log shelf)
    Proof Δ (.conj (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
      (ArithmeticReturn.checks log shelf ctx xs cs)) := by
  have data := Proof.conjRight ok
  have rows := Proof.conjRight data
  have state := Proof.conjRight rows
  have tail := Proof.conjRight state
  have queue := Proof.conjRight tail
  exact .conjIntro (.conjIntro
    (.conjIntro (.conjLeft ok) (.conjIntro (.conjLeft data)
      (.conjIntro (.conjLeft rows) (Schedule.selectEq _ _ _ _ _ _ _ _))))
    (.conjIntro (.conjLeft state) (.conjIntro (.conjLeft tail) (.conjLeft queue)))) (.conjRight queue)

set_option maxHeartbeats 1800000 in
theorem inputSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (p : Term n) :
    (SourceBudget.input k p).subst σ = SourceBudget.input k (p.subst σ) := by
  simp only [SourceBudget.input,Launch.root,packInput,Launch.limit,Launch.amount,
    BankSeed.log,BankSeed.board,BankSeed.before,BankSeed.priorPages,
    BankSeed.tape,BankSeed.births,Permanent.insert,insertLabel,level,Permanent.pages,Permanent.second,
    Permanent.first,Permanent.opening,Permanent.table,afterBirth,enlarged,Permanent.glue,Permanent.arrows,roofLabel,
    savedPage,chargedBody,Target.body,Target.pair,parts,companions,Permanent.addMove,
    Action.tag,Source.cell,Permanent.roof,Permanent.batch,pair,fst,snd,Term.subst_binary,Term.subst_unary,
    Term.subst_ternary,Term.subst_zero,Term.subst_one,numberSubst]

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
