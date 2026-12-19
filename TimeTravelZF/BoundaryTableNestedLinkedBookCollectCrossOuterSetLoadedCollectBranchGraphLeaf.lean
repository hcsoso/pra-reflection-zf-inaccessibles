import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchGapLeaf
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

namespace GraphLeaf
set_option maxHeartbeats 650000
open Source.Quote (addr)
open Library.Encode (ident)
variable {op : Numeric.GraphLeaf.Step} {o m : Nat}
def afterPair {out value₀ cert₀ : Term n}
    (pulse : Proof Δ (drawn k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (denied : Proof Δ (mem ctx (Exit.neg out)))
    (route : ∀ (i v g reg : Term n), Proof Δ (.eq
      (.ternary fallback (pair i reg) (pair v (Decode.branch pc x w ctx xs cs log shelf)) g)
      (Synthesis.request (TreeScan.push out ctx) (TreeScan.push cert₀ cs) out log shelf
        (Decode.branch pc x w ctx xs cs log shelf))))
    (make : ∀ {N p b : Term n},
      Proof Δ (Floyd.physical (snapshot k p b)) →
      Proof Δ (Color.Checked.diagonal (snapshot k p b)) →
      Proof Δ (Synthesis.ready k N table p b log (size log) w ctx xs cs (padLabels labels 2)) →
      Proof Δ (Synthesis.ready k N table p b log (size log) w (TreeScan.push out ctx)
        (TreeScan.push value₀ xs) (TreeScan.push cert₀ cs) (padLabels labels 2)))
    (guarded : ∀ {N p b : Term n},
      Proof Δ (Floyd.physical (snapshot k p b)) →
      Proof Δ (Synthesis.ready k N table p b log (size log) w ctx xs cs (padLabels labels 2)) →
      Proof Δ (Vault.checked k (padLabels labels 2) (padLabels tape 2) (snapshot k p b) w ctx xs cs) →
      Proof Δ (Vault.checked k (padLabels labels 2) (padLabels tape 2) (snapshot k p b) w
        (TreeScan.push out ctx) (TreeScan.push value₀ xs) (TreeScan.push cert₀ cs))) :
    Proof Δ (Shared.state k init (ticket (tickets rest)) (continuation k fallback) scanner a table
      (Left.Register.pack (.unary .succ i) log (padLabels labels 2) (padLabels tape 2) w shelf
        (TreeScan.push out ctx) (TreeScan.push value₀ xs) (TreeScan.push cert₀ cs) out
        (Decode.branch pc x w ctx xs cs log shelf))) := by
  have packed := Proof.conjLeft pulse
  have cargo := Proof.conjLeft packed
  have rows := Proof.conjLeft (Proof.conjRight cargo)
  have info := Proof.conjRight (Proof.conjRight cargo)
  have deep := Proof.conjRight (Proof.conjRight info)
  have guard := Proof.conjRight packed
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight guard))))))
  have move := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight pulse)))
  have ins := make (Numeric.GraphLeaf.pairPhysical move) (Numeric.GraphLeaf.pairDiagonal move) (.conjIntro rows (.conjIntro (.conjLeft (.conjRight info)) (.conjRight deep)))
  have checks := guarded (Numeric.GraphLeaf.pairPhysical move) (.conjIntro rows (.conjIntro (.conjLeft (.conjRight info)) (.conjRight deep))) checked
  have tail := Proof.conjRight pulse
  have cmd := (Proof.conjRight (Proof.conjRight (Proof.conjRight tail))).eqTrans (route _ _ _ _)
  refine Shared.write (.refl _) (.conjIntro (.conjIntro ?_ ?_) (.conjIntro (.conjLeft tail)
    (.conjIntro (.conjLeft (.conjRight tail)) (.conjIntro (memTail _ denied)
      (.conjIntro (memHead _ _) (queuedDirect cmd))))))
  · exact .conjIntro (.conjLeft cargo) (.conjIntro (.conjLeft ins)
      (.conjIntro (.conjLeft info) (.conjIntro (.conjLeft (.conjRight ins))
        (.conjIntro (.conjLeft deep) (.conjRight (.conjRight ins))))))
  · exact replaceRows packed (.refl _) checks

def play {d : Nat} (h : d ∈ Numeric.GraphLeaf.codes)
    (old : Proof Δ (branchAt k init (ticket (tickets (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)))) (continuation k fallback)
      scanner a i table pc x log labels tape w shelf ctx xs cs))
    (shape : Proof Δ (.eq x (Stock.cellTerm .zero (tagTerm d b) ctx .zero .zero))) :
    Proof Δ (drawn k init (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)) fallback scanner a i table pc x log labels tape w shelf ctx xs cs) := by
  have op := Forward.opcode shape
  have range : 10 ≤ d ∧ d ≤ 16 := by
    simp [Numeric.GraphLeaf.codes] at h
    omega
  have queued := OrdinaryRoute.queued (by omega) (by omega) (by omega)
    old shape
  exact OrdinaryRoute.playWith old (OrdinaryRoute.execute (by omega) (by omega) op queued)
    (fun i v g => Numeric.GraphLeaf.issue rest i v g pc w xs cs log shelf h op)

def draw {op : Numeric.GraphLeaf.Step}
    (hit : Proof Δ (op.test Γ x ctx))
    (old : Proof Δ (branchAt k init (ticket (tickets (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)))) (continuation k fallback)
      scanner a i table pc x log labels tape w shelf ctx xs cs)) :
    Proof Δ (drawn k init (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)) fallback scanner a i table pc x log labels tape w shelf ctx xs cs) := by
  cases op
  case trans i j l =>
    exact GraphLeaf.play (d := 10) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 10 (ident (Source.Quote.mk (Source.Quote.lit i)
        (Source.Quote.mk (Source.Quote.lit j) (Source.Quote.lit l))))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case edge i j =>
    exact GraphLeaf.play (d := 11) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 11 (ident (Source.Quote.mk (Source.Quote.lit i) (Source.Quote.lit j))))
      (Proof.conjRight hit).symmEq Library.Encode.zero Library.Encode.zero))
  case refl i =>
    exact GraphLeaf.play (d := 14) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 14 (ident (Source.Quote.lit i))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case coord i j l =>
    exact GraphLeaf.play (d := 16) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 16 (ident (Source.Quote.mk (Source.Quote.lit i)
        (Source.Quote.mk (Source.Quote.lit j) (Source.Quote.lit l))))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case cover i j =>
    exact GraphLeaf.play (d := 12) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 12 (ident (Source.Quote.mk (Source.Quote.lit i) (Source.Quote.lit j))))
      (Proof.conjRight hit).symmEq Library.Encode.zero Library.Encode.zero))
  case left i j l =>
    exact GraphLeaf.play (d := 13) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 13 (ident (Source.Quote.mk (Source.Quote.lit i)
        (Source.Quote.mk (Source.Quote.lit j) (Source.Quote.lit l))))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case right i j l =>
    exact GraphLeaf.play (d := 15) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 15 (ident (Source.Quote.mk (Source.Quote.lit i)
        (Source.Quote.mk (Source.Quote.lit j) (Source.Quote.lit l))))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
def result (op : Numeric.GraphLeaf.Step) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Branch.restart k a (Waiting.loop k init (ticket (tickets (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)))) (continuation k fallback) a (Numeric.GraphLeaf.Step.beginAt op u) j)

def program (op : Numeric.GraphLeaf.Step) (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (result op k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (op : Numeric.GraphLeaf.Step) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program op k init rest fallback) a j u)
      (result op k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (result op k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold result at h
  simp only [Branch.restartSubst,Waiting.loop,pair,Term.subst_binary,Numeric.GraphLeaf.Step.beginSubst] at h
  exact h

def handler (j₀ : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : (op.tree).check o m Γ = true) : Entry (j₀+1) init (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)) scanner where
  key := op.siteKey Γ
  reply := op.replyCode
  shadow := program op (j₀+1) init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit route
    have data := (Numeric.GraphLeaf.Step.detect op Γ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    have same := (Proof.conjRight data).symmEq
    have sent : Proof Ξ (Shared.state (j₀+1) init (ticket (tickets (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)))) (continuation (j₀+1) fallback) scanner a table
        (Numeric.GraphLeaf.Step.beginAt op u)) := by
      refine GraphLeaf.afterPair
        (draw data old) (Numeric.GraphLeaf.Step.denies ok same) ?_ ?_ ?_
      · intro i v g reg
        exact (route i v g reg).eqTrans (Numeric.GraphLeaf.Step.replyEq op i v g reg _ _ _ _ _ _ _ _)
      · intro N p b board diag rows
        exact Numeric.GraphLeaf.Step.supply ok same board diag rows
      · intro N p b board rows valid
        exact Numeric.GraphLeaf.Step.mobile ok same board rows valid
    exact DispatchAll.transport (equation op (j₀+1) init rest fallback a j u)
      (OrdinaryRoute.finish j₀ sent (leftField (leftField (Proof.refl _))) no)


end GraphLeaf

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
