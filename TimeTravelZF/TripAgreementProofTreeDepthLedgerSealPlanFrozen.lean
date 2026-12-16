import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanLand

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
namespace Seal.LeftPlan
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

/-- Archives that persist when the live context is replaced during a trip. -/
structure Frozen (Δ : List (Formula n)) (labels tape N p s log stack trees : Term n) where
  pagesOk : Proof Δ (pages labels tape N p s log)
  guard : Proof Δ (Guard.valid N p s log stack trees)
  deep : Proof Δ (Deep.Saved.valid log trees)
  book : Proof Δ (Ledger.Saved.valid labels s log trees)
  physical : Proof Δ (PhysicalSaved.valid s log trees)
  sets : Proof Δ (SetLog.valid N s labels log)
  seals : Proof Δ (ArchiveCheck.valid labels tape (size tape) s log trees)

def freeze (archive : Proof Δ (pages labels tape N p (Mixed.boardFor s t) log))
    (h : Proof Δ (SetLog.atReturn labels N p s log stack trees t r arg out))
    (ok : Proof Δ (atHead labels tape s log trees t r arg out)) :
    Frozen Δ labels tape N p (Mixed.boardFor s t) log stack trees := by
  have active := Proof.conjRight (Proof.conjRight h)
  have joint := Proof.conjLeft active
  have extra := Proof.conjRight active
  exact ⟨archive,.conjLeft (Joint.guard joint),.conjLeft (Joint.sound joint),
    Ledger.State.saved (Joint.book joint),Physical.State.saved (.conjLeft extra),
    .conjRight extra,Seal.State.saved ok⟩

def Frozen.trip (old : Frozen Δ labels tape N p s log stack trees)
    (archive : Proof Δ (pages labels tape N p (result s a d u v j z) log)) :
    Frozen Δ labels tape N p (result s a d u v j z) log stack trees := by
  have sync := Proof.conjLeft old.pagesOk
  have board := Pages.board old.pagesOk
  exact ⟨archive,Guard.trip _ _ _ _ _ _ old.guard,old.deep,
    Ledger.Saved.trip _ _ _ _ _ _ sync board old.guard old.book,
    PhysicalSaved.evolve _ old.guard old.physical,SetLog.trip _ _ _ _ _ _ old.sets,
    ArchiveCheck.trip _ _ _ _ _ _ sync board old.guard old.book old.seals⟩

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
