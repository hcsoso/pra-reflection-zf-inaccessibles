import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullReturn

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
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
open Cert (sent)
variable {arg out tape : Term n}

def receiveGeometry (D : Side Δ N s labels f t r (leftHole (bodyOf (Annotation.frame t))))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) (tag : Proof Δ (SetLog.tag t 3))
    (archive : Proof Δ (pages labels tape N p (Mixed.boardFor s t) log))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape (size tape) (lhs (sent (origin t) arg))
      (rep (Annotation.frame t)) (sealOf (sent (origin t) arg))))
    (geo : Proof Δ (TapeGeometry.valid labels tape (Mixed.boardFor s t)))
    (parts : Proof Δ (SetLog.parts labels N p s log t arg out 3)) :
    let x := sent (origin t) arg
    let a := note N s t tape x out
    Proof Δ (Geometry.ok labels (Mixed.boardFor (dst N s t tape x) a) (rebuilt N s t tape x out)) := by
  have call := frozenCaller D zero tag archive guard parts
  have data := argument D zero tag archive guard parts
  have recd := Pages.records archive
  have tick := Records.lookup recd guard
  have board := Proof.conjRight (Match.legal D recd (Pages.boundTo archive) (Pages.board archive) guard)
  have mid := Pages.trip archive (Proof.conjLeft (Proof.conjRight tick)) board
  have arg := Proof.conjLeft data
  have info := Proof.conjRight (Proof.conjLeft arg)
  exact Path.GeometryCopy.receiveAt (.conjLeft (.conjLeft arg)) call (Pages.board mid)
    (.conjRight (.conjRight info)) (.conjLeft info)
    (TapeGeometry.reopen _ _ _ _ _ recd (.conjLeft archive) (Pages.board archive) geo guard)

def continueGeometry (back : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 3))
    (selected : Proof Δ (SetLog.applies (Links.target t r)))
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p (.unary .succ i) R)
    (special : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver gate p (.unary .succ i) R) :
    Proof Δ R := by
  have h := Proof.conjLeft (Proof.conjLeft full)
  have ok := Proof.conjLeft (Proof.conjRight (Proof.conjLeft full))
  have archive := Proof.conjRight (Proof.conjRight (Proof.conjLeft full))
  have row := SetLog.fetch (Proof.conjLeft (Proof.conjRight h)) (Proof.conjLeft h) back.zero selected
  have D := row.left tag
  have guard := recover D back.zero back.back.data h ok
  have parts := SetLog.receive back.back.data h D.reply.source
  have records := Pages.records archive
  have past := Proof.conjLeft (Proof.conjRight (Records.lookup records guard))
  have legal := Match.legal D records (Pages.boundTo archive) (Pages.board archive) guard
  have old := freeze archive h ok
  have mid := old.trip (Pages.trip archive past (Proof.conjRight legal))
  have geo := Proof.conjLeft (Proof.conjRight (Proof.conjRight full))
  have saved := Geometry.State.saved (Proof.conjRight (Proof.conjRight (Proof.conjRight full)))
  have arrived := landLeft back tag selected archive h ok
  have head := receiveGeometry D back.zero tag archive guard geo parts
  exact Full.resolveReturn arrived.1 clr (Full.completeReturn mid
    (Full.moveGeometry _ _ _ _ _ _ old saved) arrived.1.site arrived.1.ticket arrived.2 head
    (TapeGeometry.evolve (fun h => h) (.conjLeft archive) (Pages.board archive) records geo)) step special

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
