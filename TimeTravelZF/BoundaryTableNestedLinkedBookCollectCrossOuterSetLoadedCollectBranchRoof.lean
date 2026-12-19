import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchUpRow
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

set_option maxHeartbeats 620000
namespace RootPair
def drawn (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels tape w shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let E := issuing k (tickets rest)
  let D := respond k fallback
  let pol := Block.policyAt k init E D
  let j := Term.unary .succ i
  let v := Batch.Mixed.reg k pol g
  let q := Decode.branch pc x w ctx xs cs log shelf
  Formula.conj (packedRows k init E D scanner a j table log (padLabels labels 2) (padLabels tape 2)
      w shelf ctx xs cs)
    (.conj (pagesAt k init (emitCode k (ticket (tickets rest))) (updateCode k (continuation k fallback)) a j log)
    (.conj (Internal.lower (Batch.Mixed.now k pol g j).grade .one)
      (.conj (Numeric.Common.pairResult k pol g i) (.eq (Block.queued k init E D g j) (.ternary fallback (pair i (v i)) (pair (v j) q) g)))))

def playWith
    (old : Proof Δ (branchAt k init (ticket (tickets rest)) (continuation k fallback) scanner
      a i table pc x log labels tape w shelf ctx xs cs))
    (output : Proof Δ (outputs k init (tickets rest) fallback
      (SourceBudget.input k a) i pc x w ctx xs cs log shelf))
    (draw : ∀ (i v g : Term n), Proof Δ
      (.eq (.ternary (tickets rest) i (pair v (Decode.branch pc x w ctx xs cs log shelf)) g)
        (Batch.Mixed.original (Command.issuePair (Generate.decode v).board (.numeral k))))) :
    Proof Δ (drawn k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs) := by
  have packed := Proof.conjLeft old
  have records := Proof.conjLeft (Proof.conjLeft packed)
  have pass := Proof.conjLeft (Proof.conjLeft records)
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have entry := Proof.conjLeft (Proof.conjRight site)
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have level := Proof.conjLeft (Proof.conjRight (Proof.conjRight frame))
  have cmd := (Proof.conjLeft output).eqTrans (draw _ _ _)
  have step := Numeric.Common.pairRun pass (.conjLeft (Batch.Mixed.reached pass)) cmd (Ordinary.live entry)
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight step))))
  have store := Proof.conjRight (Proof.conjRight records)
  have pages := PageTest.grow (op := Collect.program k) (fun h => Numeric.Common.pairSlot (PRA.under _ step) h)
    store (.conjLeft (.conjRight old))
  exact .conjIntro (LocalPair.pairRows (level₀ := .numeral k) packed cmd step)
    (.conjIntro pages (.conjIntro (replaceBound grade.symmEq (.refl _) level) (.conjIntro step (.conjRight output))))


end RootPair

namespace Roof
open Ledger Path.Retain
def play (hit : Proof Δ (Numeric.Common.enabled x ctx))
    (old : Proof Δ (branchAt k init (ticket (tickets (Numeric.Common.chain k rest))) (continuation k fallback)
      scanner a i table pc x log labels tape w shelf ctx xs cs)) :
    Proof Δ (RootPair.drawn k init (Numeric.Common.chain k rest) fallback scanner a i table pc x log labels tape w shelf ctx xs cs) := by
  have shape := Proof.conjLeft (Cert.Vault.roofFacts hit)
  have op := Forward.opcode (d₀ := 17) shape
  have queued := OrdinaryRoute.queued (by decide) (by decide) (by decide)
    old shape
  exact RootPair.playWith old (OrdinaryRoute.execute (by decide) (by decide) op queued)
    (fun i v g => Numeric.Common.issue k rest i v g pc w xs cs log shelf op)

def register (k : Nat) (init : Program 1) (rest fallback : Program 3) (a i : Term n) :=
  let pol := Block.policyAt k init (issuing k (tickets (Numeric.Common.chain k rest))) (respond k fallback)
  Batch.Mixed.reg k pol (SourceBudget.input k a) i

def beginAt (k : Nat) (init : Program 1) (rest fallback : Program 3) (a u : Term n) :=
  let t := snd (snd u)
  Numeric.Common.start k (register k init rest fallback a (fst u)) (fst u) (fst (snd u))
    (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))

theorem beginSubst {m₀ : Nat} (σ : Fin n → Term m₀) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a u : Term n) :
    (beginAt k init rest fallback a u).subst σ =
      beginAt k init rest fallback (a.subst σ) (u.subst σ) := by
  simp only [beginAt,Numeric.Common.start,Left.Register.pack,Numeric.Common.goalSubst,Numeric.Common.treeSubst,Numeric.Common.amountSubst,
    Multi.commonArg,plus,tagTerm,register,Batch.Mixed.reg,Replay.inputSubst,
    Decode.branch,tagged,TreeScan.push,Replay.headPair,Replay.books,Replay.inputs,Replay.evidence,
    Replay.data,padLabels,Travel.snoc,pair,fst,snd,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,numberSubst]

def nextState (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Branch.restart k a (Waiting.loop k init (ticket (tickets (Numeric.Common.chain k rest))) (continuation k fallback) a
    (beginAt k init rest fallback a u) j)

def program (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (nextState k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program k init rest fallback) a j u)
      (nextState k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (nextState k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold nextState at h
  simp only [Branch.restartSubst,Waiting.loop,pair,Term.subst_binary,beginSubst] at h
  exact h

def beginCall
    (old : Proof Δ (branchAt k init (ticket (tickets (Numeric.Common.chain k rest))) (continuation k fallback)
      scanner a i table pc x log labels tape w shelf ctx xs cs))
    (hit : Proof Δ (Numeric.Common.enabled x ctx))
    (route : ∀ (i v g reg : Term n), Proof Δ (.eq
      (.ternary fallback (pair i reg) (pair v (Decode.branch pc x w ctx xs cs log shelf)) g)
      (Numeric.Common.request k reg pc x w ctx xs cs log shelf))) :
    Proof Δ (Shared.state k init (ticket (tickets (Numeric.Common.chain k rest))) (continuation k fallback) scanner a table
      (Numeric.Common.start k (register k init rest fallback a i) i tape pc x log labels w shelf ctx xs cs)) := by
  have pulse := play hit old
  have denied := Proof.conjRight (Cert.Vault.roofFacts hit)
  have packed := Proof.conjLeft pulse
  have cargo := Proof.conjLeft packed
  have rows := Proof.conjLeft (Proof.conjRight cargo)
  have info := Proof.conjRight (Proof.conjRight cargo)
  have deep := Proof.conjRight (Proof.conjRight info)
  have guard := Proof.conjRight packed
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight guard))))))
  have move := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight pulse)))

  have pts := Numeric.Common.Endpoints.fromDenial (.conjLeft (.conjRight (.conjLeft (.conjLeft old)))) denied
  have ins := Numeric.Common.supply (.conjIntro rows
    (.conjIntro (.conjLeft (.conjRight info)) (.conjRight deep))) (Numeric.Common.selfAt move) (Numeric.Common.ceiling move)
    (Numeric.Common.coverEdge move (.conjLeft pts)) (Numeric.Common.coverEdge move (.conjRight pts))
  have tail := Proof.conjRight pulse
  have cmd := (Proof.conjRight (Proof.conjRight (Proof.conjRight tail))).eqTrans (route _ _ _ _)
  refine Shared.write (.refl _) (.conjIntro (.conjIntro ?_ ?_) (.conjIntro (.conjLeft tail)
    (.conjIntro (.conjLeft (.conjRight tail)) (.conjIntro (memTail _ denied)
      (.conjIntro (memHead _ _) (queuedDirect cmd))))))
  · exact .conjIntro (.conjLeft cargo) (.conjIntro (.conjLeft ins)
      (.conjIntro (.conjLeft info) (.conjIntro (.conjLeft (.conjRight ins))
        (.conjIntro (.conjLeft deep) (.conjRight (.conjRight ins))))))
  · exact replaceRows packed (.refl _) (Numeric.Common.protect checked (Numeric.Common.selfAt move))

def handler (j₀ : Nat) (init : Program 1) (rest scanner : Program 3) :
    Entry (j₀+1) init (Numeric.Common.chain (j₀+1) rest) scanner where
  key := Numeric.Common.siteKey
  reply := Numeric.Common.replyCode (j₀+1)
  shadow := program (j₀+1) init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit route
    have data := (Numeric.Common.detect (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    have sent : Proof Ξ (Shared.state (j₀+1) init (ticket (tickets (Numeric.Common.chain (j₀+1) rest))) (continuation (j₀+1) fallback) scanner a table
        (beginAt (j₀+1) init rest fallback a u)) := by
      refine beginCall old data ?_
      intro i v g reg
      exact (route i v g reg).eqTrans (Numeric.Common.replyEq (j₀+1) i v g reg _ _ _ _ _ _ _ _)
    exact DispatchAll.transport (equation (j₀+1) init rest fallback a j u)
      (OrdinaryRoute.finish j₀ sent (leftField (leftField (Proof.refl _))) no)


end Roof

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
