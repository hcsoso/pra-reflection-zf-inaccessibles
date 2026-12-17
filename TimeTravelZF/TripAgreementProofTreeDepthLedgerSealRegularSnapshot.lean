import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularRenew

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

namespace Seal.Regular
open TriggerDraw

namespace Snapshot
variable {tape : Term n}

def holds (N s labels tape p log stack trees w ctx xs ann refs ms cs : Term n) :=
  Formula.conj (Store.state N p s log stack trees w ctx xs ann refs ms cs)
    (Full.active labels tape N p s log stack trees ctx xs cs)

def schema : Formula 15 := holds (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14)

def args (N s labels tape p log stack trees w ctx xs ann refs ms cs : Term n) : Fin 15 → Term n :=
  (Fin.cases N (Fin.cases s (Fin.cases labels (Fin.cases tape (Fin.cases p (Fin.cases log (Fin.cases stack (Fin.cases trees (Fin.cases w (Fin.cases ctx (Fin.cases xs (Fin.cases ann (Fin.cases refs (Fin.cases ms (Fin.cases cs Fin.elim0)))))))))))))))

set_option maxHeartbeats 2000000 in
theorem free : QuantifierFree schema := by
  repeat' first | exact .eq _ _ | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum

set_option maxHeartbeats 3000000 in
theorem subst (N s labels tape p log stack trees w ctx xs ann refs ms cs : Term n) :
    schema.subst (args N s labels tape p log stack trees w ctx xs ann refs ms cs) = holds N s labels tape p log stack trees w ctx xs ann refs ms cs := by
  simp only [schema,holds,args,Store.state,Track.Batch.Pages.state,Track.Batch.Pages.valid,
    Track.Batch.Pages.config,Track.Batch.allRows,Track.Batch.baseAt,Env.obj,Store.valid,Store.config,
    ProofTree.config,Context.checks,Context.base,Context.linked,Full.active,LeftPlan.active,
    SetLog.readyAt,Ledger.checks,Guard.state,Guard.valid,Inspect.aligned,Deep.state,Deep.Saved.valid,
    Deep.aligned,Ledger.state,Support.clock,Color.Checked.state,Color.Checked.diagonal,
    Color.Boards.valid,Color.Boards.board,Color.Boards.archive,Color.coherent,Color.valid,
    Color.Picture.all,Saved.valid,Saved.config,TreeCheck.aligned,Physical.state,Floyd.physical,
    Floyd.boardClosed,Floyd.closed,Floyd.valid,Floyd.Symmetry.symmetric,Floyd.Action.valid,
    PhysicalSaved.valid,PhysicalSaved.config,Physical.aligned,SetLog.valid,Seal.state,
    ArchiveCheck.valid,ArchiveCheck.config,Tree.aligned,LeftPlan.pages,WidthCheck.valid,
    WidthCheck.points,WidthCheck.pages,Match.valid,Records.valid,Records.params,
    TapeGeometry.valid,Geometry.state,GeometryArchive.valid,GeometryArchive.config,Geometry.aligned,
    Inputs.aligned,Inputs.bundle,Entries.allAt,Inputs.passes,Inputs.bad,Birth.below,diagram,
    Travel.graph,count,dots,size,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst,Fin.cases_zero]
  all_goals rfl

def advance (x k : Term n) (h : Proof Δ (holds N s labels tape p log stack trees w ctx xs ann refs ms cs)) :
    let l := Term.unary .succ k
    Proof Δ (holds N (output N s x l) (Support.Check.Origin.next labels l)
      (Support.Check.Origin.next tape l) p log stack trees w ctx xs ann refs ms cs) :=
  .conjIntro (Store.advance x k (.conjLeft h))
    (Full.draw x k (.conjRight h) (Store.current (.conjLeft h)))

end Snapshot

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
