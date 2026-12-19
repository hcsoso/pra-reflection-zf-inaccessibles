import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchDownLeaf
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace OrdinaryRoute
open Service.Least.Drawing
open Service.Least.Drawing.Route

namespace Table
open Numeric.Menu (gate gateEq Routes underRoute agrees)
open TreeScan.Orient (selectYes selectNo)
open Read (subject)

namespace GapLeaf
set_option maxHeartbeats 550000
open Source.Quote (addr)
open Library.Encode (ident)
variable {op : Numeric.GapLeaf.Op} {o m : Nat} {eqn : Aux.Equation}
def play {d : Nat} (h : d ∈ Numeric.GapLeaf.codes)
    (old : Proof Δ (branchAt k init (ticket (tickets (Numeric.GapLeaf.chain rest))) (continuation k fallback)
      scanner a i table pc x log labels tape w shelf ctx xs cs))
    (shape : Proof Δ (.eq x (Stock.cellTerm .zero (tagTerm d b) ctx .zero .zero))) :
    Proof Δ (drawn k init (Numeric.GapLeaf.chain rest) fallback scanner a i table pc x log labels tape w shelf ctx xs cs) := by
  have op := Forward.opcode shape
  have range : 30 ≤ d := by simp [Numeric.GapLeaf.codes] at h; omega
  have queued := OrdinaryRoute.queued (by omega) (by omega) (by omega)
    old shape
  exact OrdinaryRoute.playWith old (OrdinaryRoute.execute (by omega) (by omega) op queued)
    (fun i v g => Numeric.GapLeaf.issue rest i v g pc w xs cs log shelf h op)

def draw {op : Numeric.GapLeaf.Op}
    (hit : Proof Δ (op.test Γ x ctx))
    (old : Proof Δ (branchAt k init (ticket (tickets (Numeric.GapLeaf.chain rest))) (continuation k fallback)
      scanner a i table pc x log labels tape w shelf ctx xs cs)) :
    Proof Δ (drawn k init (Numeric.GapLeaf.chain rest) fallback scanner a i table pc x log labels tape w shelf ctx xs cs) := by
  cases op
  case split a =>
    exact play (d := 30) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 30 (ident (num a))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case make a b =>
    exact play (d := 31) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 31 (ident (Source.Quote.mk (num a) (num b)))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case read a b =>
    exact play (d := 32) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 32 (ident (Source.Quote.mk (num a) (num b)))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
def runAt (op : Numeric.GapLeaf.Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) (yes : Bool) :=
  Branch.restart k a (Waiting.loop k init (ticket (tickets (Numeric.GapLeaf.chain rest))) (continuation k fallback) a (Numeric.GapLeaf.Op.beginAt op u yes) j)

def result (op : Numeric.GapLeaf.Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  let r := runAt op k init rest fallback a j u
  Numeric.GapLeaf.Op.choose op (Numeric.GapLeaf.Op.ownerAt u) (r true) (r false)

def program (op : Numeric.GapLeaf.Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (result op k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (op : Numeric.GapLeaf.Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program op k init rest fallback) a j u)
      (result op k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (result op k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold result at h
  simp only [Numeric.GapLeaf.Op.chooseSubst,runAt,Branch.restartSubst,Waiting.loop,pair,Term.subst_binary,Numeric.GapLeaf.Op.beginSubst,Numeric.GapLeaf.Op.ownerAt,Replay.data,fst,snd,Term.subst_unary] at h
  exact h

def advance (j₀ : Nat) {yes : Bool} (ok : op.tree.check o m Γ = true)
    (old : Proof Δ (register (j₀+1) init (ticket (tickets (Numeric.GapLeaf.chain rest))) (continuation (j₀+1) fallback) scanner a table u))
    (no : Proof Δ (DispatchAll.missed (j₀+1) init (ticket (tickets (Numeric.GapLeaf.chain rest))) (continuation (j₀+1) fallback) a j))
    (data : Proof Δ (op.test Γ (Read.subject u) (Read.context u)))
    (route : Menu.Routes Δ u fallback op.replyCode)
    (choice : Proof Δ (op.branch (Numeric.GapLeaf.Op.ownerAt u) yes)) :
    Proof Δ (Reentry.advanced (j₀+1) init (ticket (tickets (Numeric.GapLeaf.chain rest))) (continuation (j₀+1) fallback) scanner a table u
      (.ternary (program op (j₀+1) init rest fallback) a j u)) := by
  have same := (Proof.conjRight data).symmEq
  have sent : Proof Δ (Shared.state (j₀+1) init (ticket (tickets (Numeric.GapLeaf.chain rest))) (continuation (j₀+1) fallback) scanner a table
      (Numeric.GapLeaf.Op.beginAt op u yes)) := by
    refine OrdinaryRoute.afterPair
      (draw data old) (Numeric.GapLeaf.Op.denies ok same yes) ?_ ?_ ?_
    · intro i v g reg
      exact (route i v g reg).eqTrans (Numeric.GapLeaf.Op.replyEq choice i v g reg _ _ _ _ _ _ _)
    · intro N p b rows
      exact Numeric.GapLeaf.Op.supply ok same choice rows
    · intro N p b _ valid
      exact Numeric.GapLeaf.Op.mobile op yes valid
  exact DispatchAll.transport ((equation op (j₀+1) init rest fallback a j u).eqTrans
    (Numeric.GapLeaf.Op.select choice (runAt op (j₀+1) init rest fallback a j u)))
    (OrdinaryRoute.finish j₀ sent (leftField (leftField (Proof.refl _))) no)

def handler (j₀ : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : op.tree.check o m Γ = true) : Entry (j₀+1) init (Numeric.GapLeaf.chain rest) scanner where
  key := op.siteKey Γ
  reply := op.replyCode
  shadow := program op (j₀+1) init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit route
    have data := (Numeric.GapLeaf.Op.detect op Γ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    let P := Formula.eq (Numeric.GapLeaf.Op.input (Numeric.GapLeaf.Op.ownerAt u) op) .zero
    exact TreeScan.Orient.split P
      (advance j₀ (yes := true) ok (PRA.under P old) (PRA.under P no)
        (PRA.under P data) (Menu.underRoute P route) (.logical (.premise .zero)))
      (advance j₀ (yes := false) ok (PRA.under P.neg old) (PRA.under P.neg no)
        (PRA.under P.neg data) (Menu.underRoute P.neg route) (.logical (.premise .zero)))


end GapLeaf

end Table

end OrdinaryRoute

end Reentry
end Shared
end Collect
end Permit
end Loaded
end SetBirth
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
