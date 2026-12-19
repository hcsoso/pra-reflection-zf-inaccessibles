import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchRowCarry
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

namespace SupplyRow
open Ledger Path.Retain
set_option maxHeartbeats 770000
variable {op : Numeric.SupplyRow.Op} {o m : Nat}
def send (hit : Proof Δ (op.test Γ x ctx))
    (old : Proof Δ (branchAt k init (ticket (tickets (Numeric.SupplyRow.chain k rest))) (continuation k fallback)
      scanner a i table pc x log labels tape w shelf ctx xs cs)) :
    let g := SourceBudget.input k a
    let r := issuing k (tickets (Numeric.SupplyRow.chain k rest))
    let d := respond k fallback
    let pol := Block.policyAt k init r d
    let v := Batch.Mixed.reg k pol g
    let y := op.point w
    Proof Δ (.conj (.eq (Batch.Mixed.action k pol g i)
      (Batch.Mixed.numeralRow (BankTrace.Span.below (BankTrace.Span.below y)) (op.height w)))
      (.eq (Block.queued k init r d g (.unary .succ i))
        (.ternary fallback (pair i (v i)) (pair (v (.unary .succ i))
          (Decode.branch pc x w ctx xs cs log shelf)) g))) := by
  have cell := Numeric.SupplyRow.Op.shape hit
  have queued := OrdinaryRoute.queued (by decide) (by decide) (by decide)
    old cell
  have output := OrdinaryRoute.execute (by decide) (by decide) (Forward.opcode cell) queued
  exact .conjIntro ((Proof.conjLeft output).eqTrans (Numeric.SupplyRow.issue k rest _ _ _ _ _ _ _ _ _ cell))
    (.conjRight output)

def register (k : Nat) (init : Program 1) (rest fallback : Program 3) (a i : Term n) :=
  let pol := Block.policyAt k init (issuing k (tickets (Numeric.SupplyRow.chain k rest))) (respond k fallback)
  Batch.Mixed.reg k pol (SourceBudget.input k a) i


def beginAt (op : Numeric.SupplyRow.Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a u : Term n) :=
  let t := snd (snd u)
  Numeric.SupplyRow.Op.start op k (register k init rest fallback a (fst u)) (fst u) (fst (snd u))
    (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))


theorem beginSubst {m₀ : Nat} (σ : Fin n → Term m₀) (op : Numeric.SupplyRow.Op) (k : Nat) (init : Program 1)
    (rest fallback : Program 3) (a u : Term n) :
    (beginAt op k init rest fallback a u).subst σ =
      beginAt op k init rest fallback (a.subst σ) (u.subst σ) := by
  simp only [beginAt,Numeric.SupplyRow.Op.start,Left.Register.pack,Numeric.SupplyRow.Op.proofSubst,Numeric.SupplyRow.Op.offered,Depth.Row.supply,
    Numeric.SupplyRow.Op.answer,Depth.Bank.argument,Depth.Bank.trace,Depth.Bank.owner,Numeric.SupplyRow.Op.base,width,debit,chargedBody,Target.body,Target.pair,parts,companions,charge,
    Command.pointer,controls,Generate.decode,
    Numeric.SupplyRow.Op.height,Paste.rowLevel,Facts.level,Library.Partial.Walk.code,Env.nums,Numeric.SupplyRow.Op.point,Facts.pt,Env.get,
    Env.obj,Numeric.SupplyRow.token,Multi.row,Multi.triple,BankTrace.Span.below,evidencePair,val,plus,joinCode,
    tagTerm,register,Batch.Mixed.reg,Replay.inputSubst,Prefix.tags,Prefix.table,RowBatch.blanks,
    Labels.blanks,Decode.branch,tagged,TreeScan.push,Replay.headPair,Replay.books,Replay.inputs,
    Replay.evidence,Replay.data,pair,fst,snd,tl,hd,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,numberSubst]

def nextState (op : Numeric.SupplyRow.Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Branch.restart k a (Waiting.loop k init (ticket (tickets (Numeric.SupplyRow.chain k rest))) (continuation k fallback) a
    (beginAt op k init rest fallback a u) j)

def program (op : Numeric.SupplyRow.Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (nextState op k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (op : Numeric.SupplyRow.Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program op k init rest fallback) a j u)
      (nextState op k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (nextState op k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold nextState at h
  simp only [Branch.restartSubst,Waiting.loop,pair,Term.subst_binary,beginSubst] at h
  exact h



def beginCall (ok : op.tree.check o m Γ = true)
    (old : Proof Δ (branchAt k init (ticket (tickets (Numeric.SupplyRow.chain k rest))) (continuation k fallback)
      scanner a i table pc x log labels tape w shelf ctx xs cs))
    (hit : Proof Δ (op.test Γ x ctx))
    (route : ∀ (i v g reg : Term n), Proof Δ (.eq
      (.ternary fallback (pair i reg) (pair v (Decode.branch pc x w ctx xs cs log shelf)) g)
      (op.request k reg pc x w ctx xs cs log shelf))) :
    Proof Δ (Shared.state k init (ticket (tickets (Numeric.SupplyRow.chain k rest))) (continuation k fallback) scanner a table
      (op.start k (register k init rest fallback a i) i tape pc x log labels w shelf ctx xs cs)) := by
  have out := send hit old
  have need := Numeric.SupplyRow.Op.premises ok (Proof.conjRight hit).symmEq
  have pre := Proof.conjLeft (Proof.conjLeft old)
  have cur := Proof.conjLeft (Proof.conjLeft pre)
  have info := Proof.conjRight (Proof.conjRight pre)
  have deep := Proof.conjRight (Proof.conjRight info)
  have source : Proof Δ (Synthesis.ready k (header (SourceBudget.input k a)).budget table
      (Generate.decode (register k init rest fallback a i)).log
      (Generate.decode (register k init rest fallback a i)).board log (size log) w ctx xs cs labels) :=
    .conjIntro (.conjLeft (.conjRight pre)) (.conjIntro
      (.conjLeft (.conjRight info)) (.conjRight deep))
  have bank := Numeric.DownLeaf.bankAt source (.conjLeft need)
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have level := Proof.conjLeft (Proof.conjRight (Proof.conjRight frame))
  have fuel := Ordinary.live (.conjLeft (.conjRight site))
  have pulse := MixedRow.play pre (.conjRight (.conjLeft old)) bank fuel (.conjLeft out)
  have done := Proof.conjLeft pulse
  have move := Proof.conjLeft (Proof.conjRight done)
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (move))))))))))
  have saved := Proof.conjRight pulse
  have cmd := (Proof.conjRight out).eqTrans (route _ _ _ _)
  have guard := Proof.conjLeft (Proof.conjRight (Proof.conjRight saved))
  have rows := Proof.conjRight (Proof.conjRight (Proof.conjRight saved))
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight guard))))))
  have mark := BankTrace.target (Proof.conjLeft (Proof.conjRight cur)) bank
  have triple := BankTrace.Span.unpack (BankTrace.Span.supportAt (.conjLeft cur) mark)
  have pageEq := Numeric.SupplyRow.page k (Proof.conjLeft move) (.conjLeft (.conjRight move))
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight done)))
  have issued := Numeric.SupplyRow.land (w := w) (a := .numeral op.slot) (e := val (num op.indexTerm))
    triple.hx pageEq (.refl _) body
  have ins := Numeric.SupplyRow.deliver (.conjIntro (.conjLeft rows) (.conjIntro (.conjRight rows) (.conjRight deep)))
    checked issued
  have pages := PageTest.grow (op := Collect.program k) (fun {A l z} slot =>
    BankTrace.replaceSlot (PRA.under A (Proof.conjLeft move))
      (RowBatch.saveSlot (header (SourceBudget.input k a)).budget (op.height w)
        (PRA.under A (Batch.chargedLive triple.hx)) slot))
    (Proof.conjRight (Proof.conjRight (Proof.conjLeft pre))) (.conjLeft (.conjRight old))
  refine Shared.write (.refl _) (.conjIntro (.conjIntro ?_ ?_) (.conjIntro pages
    (.conjIntro (replaceBound grade.symmEq (.refl _) level) (.conjIntro (memTail _ (.conjRight need))
      (.conjIntro (memHead _ _) (queuedDirect cmd))))))
  · exact .conjIntro (.conjLeft saved) (.conjIntro (.conjLeft (.conjLeft ins))
      (.conjIntro (.conjLeft (.conjRight saved)) (.conjIntro (.conjLeft (.conjRight (.conjLeft ins)))
        (.conjIntro (.conjLeft deep) (.conjRight (.conjRight (.conjLeft ins)))))))
  · exact .conjIntro (.conjLeft guard) (.conjIntro (.conjLeft (.conjRight guard))
      (.conjIntro (.conjLeft (.conjRight (.conjRight guard)))
      (.conjIntro (.conjLeft (.conjRight (.conjRight (.conjRight guard))))
      (.conjIntro (.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight guard)))))
      (.conjIntro (.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight guard))))))
      (.conjIntro (.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight guard)))))))
        (.conjRight ins)))))))

def handler (j₀ : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : op.tree.check o m Γ = true) :
    Entry (j₀+1) init (Numeric.SupplyRow.chain (j₀+1) rest) scanner where
  key := op.siteKey Γ
  reply := op.replyCode (j₀+1)
  shadow := program op (j₀+1) init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit route
    have data := (Numeric.SupplyRow.Op.detect op Γ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    have sent : Proof Ξ (Shared.state (j₀+1) init (ticket (tickets (Numeric.SupplyRow.chain (j₀+1) rest))) (continuation (j₀+1) fallback) scanner a table
        (beginAt op (j₀+1) init rest fallback a u)) := by
      refine beginCall ok old data ?_
      intro i v g reg
      exact (route i v g reg).eqTrans (op.replyEq (j₀+1) i v g reg _ _ _ _ _ _ _ _)
    exact DispatchAll.transport (equation op (j₀+1) init rest fallback a j u)
      (OrdinaryRoute.finish j₀ sent (leftField (leftField (Proof.refl _))) no)




end SupplyRow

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
