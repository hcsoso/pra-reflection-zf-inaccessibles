import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackSelection

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}


namespace Uniform

set_option maxHeartbeats 5000000 in
theorem ordinarySubst {d : Nat} (σ : Fin n → Term d) (driver : Program 4)
    (p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs : Term n) :
    (ordinary driver p i labels tape g s x ctx pc w xs log stack trees ann refs ms cs).subst σ =
      ordinary driver (p.subst σ) (i.subst σ) (labels.subst σ) (tape.subst σ) (g.subst σ) (s.subst σ) (x.subst σ) (ctx.subst σ) (pc.subst σ) (w.subst σ) (xs.subst σ) (log.subst σ) (stack.subst σ) (trees.subst σ) (ann.subst σ) (refs.subst σ) (ms.subst σ) (cs.subst σ) := by
  simp only [Agreement.ProofTree.Context.base,Agreement.ProofTree.Context.checks,
    Agreement.ProofTree.Context.linked,Agreement.ProofTree.Guard.state,
    Agreement.ProofTree.Guard.valid,Agreement.ProofTree.Store.config,Agreement.ProofTree.Store.live,
    Agreement.ProofTree.Store.state,Agreement.ProofTree.Store.valid,Agreement.ProofTree.config,
    Agreement.Rows.done,Agreement.Rows.positions,Agreement.Track.Batch.Pages.config,
    Agreement.Track.Batch.Pages.state,Agreement.Track.Batch.Pages.valid,Agreement.Track.Batch.allRows,
    Agreement.Track.Batch.baseAt,Depth.Color.Boards.archive,Depth.Color.Boards.board,
    Depth.Color.Boards.valid,Depth.Color.Checked.diagonal,Depth.Color.Checked.state,
    Depth.Color.Picture.all,Depth.Color.Picture.allSchema,Depth.Color.Picture.valid,
    Depth.Color.coherent,Depth.Color.valid,Depth.Deep.Saved.valid,Depth.Deep.aligned,Depth.Deep.state,
    Depth.Inspect.aligned,Depth.admits,Depth.archive,Depth.origins,Depth.ready,Depth.sites,
    Internal.Driver.budget,Internal.Driver.past,Internal.Driver.stage,Internal.Script.Scan.hd,
    Internal.boardOf,Internal.good,Internal.lower,Internal.pastOf,Internal.tapeOf,Internal.whole,
    Ledger.Floyd.Action.valid,Ledger.Floyd.Symmetry.symmetric,Ledger.Floyd.boardClosed,
    Ledger.Floyd.closed,Ledger.Floyd.physical,Ledger.Floyd.valid,Ledger.Physical.aligned,
    Ledger.Physical.state,Ledger.PhysicalSaved.config,Ledger.PhysicalSaved.valid,Ledger.Saved.config,
    Ledger.Saved.valid,Ledger.SetLog.readyAt,Ledger.SetLog.valid,Ledger.TreeCheck.aligned,
    Ledger.active,Ledger.checks,Ledger.state,Ledger.synced,Ledger.tape,Numeric.historyTerm,
    Numeric.stageTerm,Seal.ArchiveCheck.config,Seal.ArchiveCheck.valid,Seal.Clear.archive,
    Seal.Clear.state,Seal.Full.active,Seal.Geometry.aligned,Seal.Geometry.state,
    Seal.GeometryArchive.config,Seal.GeometryArchive.valid,Seal.LeftPlan.active,Seal.LeftPlan.pages,
    Seal.Match.valid,Seal.Records.params,Seal.Records.valid,Seal.TapeGeometry.valid,Seal.Tree.aligned,
    Seal.WidthCheck.pageSchema,Seal.WidthCheck.pages,Seal.WidthCheck.points,Seal.WidthCheck.schema,
    Seal.WidthCheck.sized,Seal.WidthCheck.valid,Seal.state,Stopping.Data.legalAt,
    Stopping.GameCode.accepts,Travel.Anchor.index,Travel.Anchor.initial,Travel.Anchor.packed,
    Travel.Anchor.point,Travel.Anchor.span,Travel.Anchor.total,Travel.Anchor.track,
    Travel.Anchor.valid,Travel.Birth.amount,Travel.Birth.below,Travel.Birth.boundedEdge,
    Travel.Birth.controls,Travel.Birth.count,Travel.Birth.diagram,Travel.Birth.pin,
    Travel.Funding.cost,Travel.Funding.demand,Travel.Funding.depth,Travel.Funding.reserve,
    Travel.Inputs.Archive.Entries.allAt,Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed.sites,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.Support.clock,Travel.Inputs.aligned,
    Travel.Inputs.bad,Travel.Inputs.bundle,Travel.Inputs.inRange,Travel.Inputs.passes,
    Travel.Placement.entries,Travel.Placement.part,Travel.Placement.summary,Travel.Placement.tailAt,
    Travel.Reindex.child,Travel.Reindex.compiledTable,Travel.Reindex.onTape,Travel.Reindex.stage,
    Travel.Reindex.tableAt,Travel.cat,Travel.dots,Travel.drop,Travel.fst,Travel.graph,Travel.history,
    Travel.mem,Travel.pair,Travel.plus,Travel.size,Travel.slot,Travel.snd,Travel.stamp,Travel.width,
    TreeScan.Env.get,TreeScan.Env.live,TreeScan.Env.obj,TreeScan.Env.peak,TreeScan.ctx,
    TreeScan.fields,TreeScan.push,ordinary,Term.numeral,Formula.subst,Term.subst_unary,Term.subst_binary,
    Term.subst_ternary,Term.subst_zero,Term.subst_one]
  all_goals rfl

set_option maxHeartbeats 5000000 in
theorem pendingSubst {d : Nat} (σ : Fin n → Term d) (driver : Program 4)
    (p i labels tape g s log stack trees t r arg out : Term n) :
    (pending driver p i labels tape g s log stack trees t r arg out).subst σ =
      pending driver (p.subst σ) (i.subst σ) (labels.subst σ) (tape.subst σ) (g.subst σ) (s.subst σ) (log.subst σ) (stack.subst σ) (trees.subst σ) (t.subst σ) (r.subst σ) (arg.subst σ) (out.subst σ) := by
  simp only [Agreement.ProofTree.Context.base,Agreement.ProofTree.Context.checks,
    Agreement.ProofTree.Context.linked,Agreement.ProofTree.Guard.state,
    Agreement.ProofTree.Guard.valid,Agreement.ProofTree.Store.config,Agreement.ProofTree.Store.live,
    Agreement.ProofTree.Store.returned,Agreement.ProofTree.Store.state,
    Agreement.ProofTree.Store.valid,Agreement.ProofTree.config,Agreement.Rows.done,
    Agreement.Rows.positions,Agreement.Track.Batch.Pages.config,Agreement.Track.Batch.Pages.state,
    Agreement.Track.Batch.Pages.valid,Agreement.Track.Batch.allRows,Agreement.Track.Batch.baseAt,
    Agreement.Track.Batch.noteAt,Agreement.Track.Batch.refAt,Depth.Color.Boards.archive,
    Depth.Color.Boards.board,Depth.Color.Boards.valid,Depth.Color.Checked.diagonal,
    Depth.Color.Checked.state,Depth.Color.Picture.all,Depth.Color.Picture.allSchema,
    Depth.Color.Picture.valid,Depth.Color.coherent,Depth.Color.valid,Depth.Deep.Saved.valid,
    Depth.Deep.aligned,Depth.Deep.state,Depth.Inspect.aligned,Depth.archive,Depth.origins,Depth.sites,
    Internal.Driver.budget,Internal.Driver.past,Internal.Driver.stage,Internal.Script.Scan.hd,
    Internal.Script.Scan.nonzeroTerm,Internal.boardOf,Internal.good,Internal.lower,Internal.pastOf,
    Internal.tapeOf,Internal.whole,Ledger.Floyd.Action.valid,Ledger.Floyd.Symmetry.symmetric,
    Ledger.Floyd.boardClosed,Ledger.Floyd.closed,Ledger.Floyd.physical,Ledger.Floyd.valid,
    Ledger.Physical.aligned,Ledger.Physical.state,Ledger.PhysicalSaved.config,
    Ledger.PhysicalSaved.valid,Ledger.Saved.config,Ledger.Saved.valid,Ledger.SetLog.atReturn,
    Ledger.SetLog.readyAt,Ledger.SetLog.valid,Ledger.TreeCheck.aligned,Ledger.checks,Ledger.resumed,
    Ledger.special,Ledger.state,Ledger.synced,Ledger.tape,Numeric.historyTerm,Numeric.stageTerm,
    PRLogic.Formula.neg,Seal.ArchiveCheck.config,Seal.ArchiveCheck.valid,Seal.Clear.archive,
    Seal.Full.completeAt,Seal.Full.sourceLive,Seal.Geometry.aligned,Seal.Geometry.state,
    Seal.GeometryArchive.config,Seal.GeometryArchive.valid,Seal.LeftPlan.atHead,
    Seal.LeftPlan.completeAt,Seal.LeftPlan.pages,Seal.Match.valid,Seal.Records.params,
    Seal.Records.valid,Seal.TapeGeometry.valid,Seal.Tree.aligned,Seal.WidthCheck.pageSchema,
    Seal.WidthCheck.pages,Seal.WidthCheck.points,Seal.WidthCheck.schema,Seal.WidthCheck.sized,
    Seal.WidthCheck.valid,Seal.state,Stopping.Data.legalAt,Stopping.GameCode.accepts,
    Travel.Anchor.index,Travel.Anchor.initial,Travel.Anchor.packed,Travel.Anchor.point,
    Travel.Anchor.span,Travel.Anchor.total,Travel.Anchor.track,Travel.Anchor.valid,Travel.Birth.below,
    Travel.Birth.boundedEdge,Travel.Birth.count,Travel.Birth.diagram,Travel.Denials.held,
    Travel.Denials.live,Travel.Denials.rank,Travel.Exit.branch,Travel.Funding.required,
    Travel.Funding.shifted,Travel.Inputs.Annotation.counter,Travel.Inputs.Annotation.deps,
    Travel.Inputs.Annotation.frame,Travel.Inputs.Annotation.keyData,Travel.Inputs.Annotation.keyDot,
    Travel.Inputs.Annotation.left,Travel.Inputs.Annotation.markData,Travel.Inputs.Annotation.markDot,
    Travel.Inputs.Annotation.origin,Travel.Inputs.Annotation.page,Travel.Inputs.Annotation.pivot,
    Travel.Inputs.Archive.Entries.allAt,Travel.Inputs.Archive.Ledger.entry,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed.boardFor,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed.destination,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed.frameFor,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed.guarded,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed.nextFor,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed.sites,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed.traceFor,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.Support.clock,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.active,
    Travel.Inputs.Archive.Links.Cert.Vault.Special.dest,Travel.Inputs.Archive.Links.Cert.details,
    Travel.Inputs.Archive.Links.Cert.pointer,Travel.Inputs.Archive.Links.Cert.sent,
    Travel.Inputs.Archive.Links.children,Travel.Inputs.Archive.Links.compatible,
    Travel.Inputs.Archive.Links.context,Travel.Inputs.Archive.Links.fixedPart,
    Travel.Inputs.Archive.Links.notes,Travel.Inputs.Archive.Links.number,
    Travel.Inputs.Archive.Links.pointsTo,Travel.Inputs.Archive.Links.record,
    Travel.Inputs.Archive.Links.shape,Travel.Inputs.Archive.Links.site,
    Travel.Inputs.Archive.Links.sourceF,Travel.Inputs.Archive.Links.target,Travel.Inputs.aligned,
    Travel.Inputs.bad,Travel.Inputs.bundle,Travel.Inputs.inRange,Travel.Inputs.passes,
    Travel.Reindex.onTape,Travel.Reindex.stage,Travel.credit,Travel.dots,Travel.fields,Travel.fst,
    Travel.graph,Travel.history,Travel.mem,Travel.move,Travel.pair,Travel.plus,Travel.result,
    Travel.same,Travel.size,Travel.slot,Travel.snd,Travel.snoc,Travel.stamp,Travel.width,
    TreeScan.Env.get,TreeScan.Env.obj,TreeScan.provesAt,TreeScan.push,pending,Term.numeral,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_ternary,Term.subst_zero,Term.subst_one]
  all_goals rfl

end Uniform
end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
