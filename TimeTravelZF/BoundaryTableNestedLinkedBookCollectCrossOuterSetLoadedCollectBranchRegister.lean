import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectWaitingExit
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

set_option linter.unusedSimpArgs false in
theorem branchSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback scanner : Program 3) (a i table pc x log labels tape w shelf ctx xs cs : Term n) :
    (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs).subst σ =
    branchAt k init rest fallback scanner (a.subst σ) (i.subst σ) (table.subst σ) (pc.subst σ) (x.subst σ) (log.subst σ) (labels.subst σ) (tape.subst σ) (w.subst σ) (shelf.subst σ) (ctx.subst σ) (xs.subst σ) (cs.subst σ) := by
  simp only [branchAt,packedRows,cargo,records,pagesAt,PageTest.holds,Branch.subst,Records.holds,Labels.current,Labels.aligned,Labels.tape,
    Book.current,Book.holds,SourceLog.holds,Store.holds,Store.params,Safe.valid,Transfer.Dest.sites,
    SetLog.valid,Selected.localSite,Placement.part,Placement.tailAt,Placement.entries,Travel.drop,Travel.cat,
    Ordinary.entry,Ordinary.need,Ordinary.bump,Ordinary.twice,Frame.fuel,Command.pointer,
    covered,depth,demand,Placement.summary,Env.live,Env.peak,Env.obj,Internal.lower,
    WidthScan.valid,WidthScan.run,WidthScan.key,WidthScan.reserve,Travel.plus,TreeScan.provesAt,
    Shelf.valid,Parametric.Checked.checks,Tail.checks,Ledger.Physical.aligned,TreeCheck.aligned,
    ArithmeticReturn.checks,Deep.Saved.valid,Deep.aligned,Entries.allAt,
    Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,Context.base,ProofTree.config,Nested.world,
    Travel.mapped,Grid.indices,snapshot,Supply.archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,parts,controls,width,
    Block.queued,Controller.saved,Controller.run,Decode.branch,tagged,Batch.Mixed.now,Generate.decode,
    Batch.Mixed.reg,History.header,inputSubst,size,pair,fst,snd,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst]


def schema (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) : Formula 13 :=
  branchAt k init rest fallback scanner (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
    (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12)

theorem free (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    QuantifierFree (schema k init rest fallback scanner) := by
  repeat first | apply QuantifierFree.conj | apply QuantifierFree.imp | apply QuantifierFree.falsum | exact .eq _ _

theorem inst (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels tape w shelf ctx xs cs : Term n) :
    (schema k init rest fallback scanner).subst (Shared.values a i table pc x log labels tape w shelf ctx xs cs) =
      branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs := by
  unfold schema
  rw [branchSubst]
  rfl

def register (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table u : Term n) :=
  let t := snd (snd u)
  branchAt k init rest fallback scanner a (fst u) table (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (snd u)) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))

theorem registerSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback scanner : Program 3) (a table u : Term n) :
    (register k init rest fallback scanner a table u).subst σ =
      register k init rest fallback scanner (a.subst σ) (table.subst σ) (u.subst σ) := by
  simp only [register,branchSubst,Replay.headPair,Replay.books,Replay.inputs,Replay.evidence,
    Replay.data,fst,snd,Term.subst_unary]

theorem registerFree (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table u : Term n) :
    QuantifierFree (register k init rest fallback scanner a table u) := by
  repeat first | apply QuantifierFree.conj | apply QuantifierFree.imp | apply QuantifierFree.falsum | exact .eq _ _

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
