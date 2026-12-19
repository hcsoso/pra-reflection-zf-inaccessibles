import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterMinRows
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
namespace Vault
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
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace LeastLeaf
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)



open Service.Least.Drawing
open Source.Quote (addr)
open Library.Encode (ident presentAt)
open Links (memberBridge)

structure Op where
  predicate : Aux.F
  term : Aux.Num
  deriving DecidableEq

namespace Op
def tree (op : Op) := Aux.Tree.least op.predicate op.term
variable {op : Op} {o m : Nat}

def test (op : Op) (Γ : Aux.Ctx) (x ctx : Term n) :=
  Formula.conj (.eq x (val (addr op.tree Γ))) (.eq ctx (val (Library.Encode.env Γ)))

def siteKey (op : Op) (Γ : Aux.Ctx) :=
  Inputs.Test.code (op.test Γ (.var 0) (.var 1) (n := 2))

def detect (op : Op) (Γ : Aux.Ctx) (x g : Term n) :
    Inputs.Test.Reflects (Fin.cases x (Fin.cases g Fin.elim0)) (op.siteKey Γ) (op.test Γ x g) := by
  have free : QuantifierFree (op.test Γ (.var 0) (.var 1) (n := 2)) := .conj (.eq _ _) (.eq _ _)
  have ok := Inputs.Test.correct (Fin.cases x (Fin.cases g Fin.elim0)) free
  have eq : (op.test Γ (.var 0) (.var 1)).subst (Fin.cases x (Fin.cases g Fin.elim0)) =
      op.test Γ x g := by
    simp only [test,val,Formula.subst,Term.subst_binary,Term.subst_zero]
    rfl
  rw [eq] at ok
  exact ok




def shape (hit : Proof Δ (op.test Γ x ctx)) :
    Proof Δ (.eq x (Travel.Funding.terminal 26
      (Route.payload op.predicate op.term) ctx)) := by
  let A := op.predicate
  let t := op.term
  have same := (Proof.conjRight hit).symmEq
  have present := Library.Encode.ident (Δ := Δ) (form (A.instN t))
  have args := TreeScan.Library.Encode.join
    (TreeScan.Library.Encode.join (TreeScan.Library.Encode.ident (form A)) (TreeScan.Library.Encode.ident (num t)))
    (TreeScan.Library.Encode.join present (TreeScan.Library.Encode.ident (form (Aux.leastNumber A).neg)))
  have shape := TreeScan.Library.Encode.cell 0 (TreeScan.Library.Encode.tag 26 args) same
    TreeScan.Library.Encode.zero TreeScan.Library.Encode.zero
  exact (Proof.conjLeft hit).eqTrans shape

def prepare (ok : op.tree.check o m Γ = true)
    (hit : Proof Δ (op.test Γ x ctx))
    (old : Proof Δ (Replay.active k init (Service.emitAt k rest) (Service.update k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs)) :
    Proof Δ (Service.Least.Drawing.incoming k init rest fallback scanner op.predicate op.term
      a i table labels log shelf w ctx xs cs) := by
  let A := op.predicate
  let t := op.term
  have same := (Proof.conjRight hit).symmEq
  have ready := Replay.recover old
  have deep := Proof.conjRight ready
  have live := Proof.conjLeft ready
  have state := Proof.conjLeft live
  have site := Proof.conjLeft (Proof.conjRight state)
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight state))
  have checks := Proof.conjLeft (Proof.conjRight (Proof.conjRight live))
  have entry := Proof.conjLeft (Proof.conjRight site)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight data))
  simp only [tree,Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  have present := TreeScan.Library.Encode.ident (Δ := Δ) (form (A.instN t))
  have absent := TreeScan.Library.Encode.tag (Δ := Δ) 8 (Minimum.goalEq A)
  have yes := memberBridge (presentAt same ok.1.2 present)
  have no := memberBridge (presentAt same ok.2 absent)
  have cur := Proof.conjLeft (Proof.conjLeft state)
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have credit := originalCost rows safe no
  exact .conjIntro (.conjIntro (.conjLeft state) (.conjLeft (.conjRight live)))
    (.conjIntro (.conjIntro rows (.conjIntro checks (.conjRight deep)))
      (.conjIntro (.conjLeft deep) (.conjIntro yes (.conjIntro no
        (.conjIntro (.conjLeft entry) (.conjIntro (.conjLeft data)
          (.conjIntro credit (.conjIntro (Ordinary.live entry) grade))))))))


end Op
end LeastLeaf
end Numeric
end Outer
end Vault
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
