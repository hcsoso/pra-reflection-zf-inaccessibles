import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularEvidence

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

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

def Evidence.selected (old : Proof Δ (Snapshot.holds N s labels tape p log stack trees w ctx xs ann refs ms cs))
    (hit : Proof Δ (mem ctx (joinCode 1 i j))) :
    Evidence Δ labels tape s (Facts.pt w i) (Facts.pt w j) (Exit.get ctx xs (joinCode 1 i j)) := by
  have rows := Proof.conjLeft old
  have base := Proof.conjLeft (Proof.conjRight old)
  have joint := Proof.conjLeft (Proof.conjLeft base)
  exact ⟨Atomic.transfer ⟨.refl _,fun h => h,fun h => h⟩ ((headEq _ _).eqTrans (headEq _ _).symmEq)
      (Inspect.lookup rows (.conjRight (Joint.guard joint)) hit),
    Facts.lookupMember rows (Ledger.State.active (Joint.book joint)) hit,
    Physical.lookupMember rows (Physical.State.active (.conjLeft (.conjRight (.conjLeft base)))) hit,
    Graph.lookup rows (Seal.State.active (.conjLeft (.conjRight base))) hit,
    Geometry.lookupMember rows (Geometry.State.active (.conjRight (.conjRight (.conjRight old)))) hit⟩

def Entry.evidence (h : Entry Δ labels tape N p s log w (joinCode 1 i j) m c) :
    Evidence Δ labels tape s (Facts.pt w i) (Facts.pt w j) m := by
  have data := Proof.conjLeft h.proof
  have tree := Proof.conjLeft data
  have safe := Proof.conjLeft (Inspect.read tree (Proof.conjLeft (Proof.conjRight data)))
  have root := TreeCheck.read tree (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  have fact := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjLeft root))) (headEq _ _)
  have L := mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (leftField 1 i j)
  have R := mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (rightField 1 i j)
  exact ⟨Atomic.transfer ⟨.refl _,fun v => v,fun v => v⟩ ((headEq _ _).eqTrans (headEq _ _).symmEq) safe,
    Facts.changeMember L R (.conjRight fact),literal h.proof,
    Graph.move L R (.impElim (.conjLeft (Tree.read tree h.record)) (headEq _ _)),
    Geometry.change L R (.refl _) (.impElim (.conjLeft (.conjLeft (Geometry.read tree h.geometry))) (headEq _ _))⟩

def Entry.overlap (h : Entry Δ labels tape N p s log w (tagTerm 10 matrix) x c)
    (reps : Proof Δ (.eq (Env.obj w) (push a (push y .zero)))) :
    Evidence Δ labels tape s (lhs x) a (lhs (rhs x)) := by
  have tree := Proof.conjLeft (Proof.conjLeft h.proof)
  have body := Proof.conjRight (Proof.conjRight (SetLog.unpack h.proof))
  have branch := Proof.conjLeft (Proof.conjLeft body)
  have left : Entry Δ labels tape N p s log (Env.extended false w (lhs x)) (joinCode 1 .zero .one)
      (lhs (rhs x)) (lhs (lhs c)) :=
    ⟨.conjLeft (.conjRight (SetLog.separate body)),
      .conjLeft (Tree.split branch (Tree.unpackObject tree h.record)),
      .conjLeft (Geometry.split branch (Geometry.unpackObject tree h.geometry))⟩
  have eq := points (lhs x) reps
  exact left.evidence.move (.conjLeft eq) (.conjLeft (.conjRight eq))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
