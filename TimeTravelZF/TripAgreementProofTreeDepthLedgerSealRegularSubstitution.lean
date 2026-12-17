import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularSnapshot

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
open Support.Check.Origin (blank)

set_option maxHeartbeats 3000000 in
theorem substHolds {d : Nat} (σ : Fin n → Term d) (N s labels tape p log stack trees w ctx xs ann refs ms cs : Term n) :
    (holds N s labels tape p log stack trees w ctx xs ann refs ms cs).subst σ = holds (N.subst σ) (s.subst σ) (labels.subst σ) (tape.subst σ) (p.subst σ) (log.subst σ) (stack.subst σ) (trees.subst σ) (w.subst σ) (ctx.subst σ) (xs.subst σ) (ann.subst σ) (refs.subst σ) (ms.subst σ) (cs.subst σ) := by
  simp only [holds,Store.state,Track.Batch.Pages.state,Track.Batch.Pages.valid,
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
    Term.subst_zero]
  all_goals rfl

theorem qf (N s labels tape p log stack trees w ctx xs ann refs ms cs : Term n) : QuantifierFree (holds N s labels tape p log stack trees w ctx xs ann refs ms cs) := by
  repeat' first | exact .eq _ _ | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum

def changeBoard {l' t' : Term n} (es : Proof Δ (.eq s t)) (elabels : Proof Δ (.eq labels l'))
    (etape : Proof Δ (.eq tape t')) (old : Proof Δ (holds N s labels tape p log stack trees w ctx xs ann refs ms cs)) :
    Proof Δ (holds N t l' t' p log stack trees w ctx xs ann refs ms cs) := by
  rw [← subst] at old ⊢
  exact Annotation.transport (A := schema) free (consEq (.refl _) (consEq es (consEq elabels (consEq etape (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (fun i => Fin.elim0 i)))))))))))))))) old

def twice : Program 1 := blank.apply₁ blank
def extend (l k : Term n) := Term.binary (Internal.walk twice) k l

def labelsStep (l k : Term n) :
    Proof Δ (.eq (extend l (.unary .succ k)) (Support.Check.Origin.next (extend l k) .one)) := by
  let v := extend l k
  let ys : Fin 1 → Term n := Fin.cases v Fin.elim0
  have first := (walkSucc (Δ := Δ) blank .zero v).eqTrans (mapOne blank (walkZero blank v))
  have more := (walkSucc (Δ := Δ) blank .zero (Support.Check.Origin.pad v .one)).eqTrans
    (mapOne blank ((walkZero _ _).eqTrans first))
  exact (walkSucc twice k l).eqTrans ((unaryComp blank blank ys (.refl _)).eqTrans more.symmEq)

end Snapshot

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
