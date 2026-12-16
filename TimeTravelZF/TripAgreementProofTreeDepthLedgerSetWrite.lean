import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetGate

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

namespace SetLog
open Support (clock)
open Support.Check (which)
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw

open Support.Check.Origin (nextKeep stampKeep insertionLabel insertGrades collectionGrades)

def cut (g pc w xs ann refs : Term n) (old : Proof Δ (valid N s labels log))
    (ok : Proof Δ (provesAt Library.rule l (push f ctx))) :
    Proof Δ (valid N (Exit.dst N s g) (Support.Check.Origin.next labels (.numeral 2))
      (Links.add N s g f ctx pc w xs l ann refs log)) :=
  append (draw (Anchor.index s g) (.numeral 2) (fun h => nextKeep _ h) old)
    (Support.Check.ordinary _ _ _ _ (Cert.Vault.Special.checked ok))
    (.impIntro (.absurd (.impElim (PRA.under _ (Cert.Vault.Special.checked ok)) assumeEq)))

def insert (x y w : Term n) (old : Proof Δ (valid N s labels log))
    (sync : Proof Δ (.eq (size labels) (clock s)))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (sc : Proof Δ (fitsAt d c))
    (paid : Proof Δ (Internal.lower N (required (insertTarget i b c)))) :
    Proof Δ (valid N (inserted N s x y) (insertionTape labels c (Env.obj w))
      (insertLog N s x y log w c)) := by
  let u := post N s x .zero
  let v := post N u y .zero
  let tape := insertionTape labels c (Env.obj w)
  have stamp := insertionLabel c (Env.obj w) sync
  have grade := insertGrades paid
  have credit := Support.Check.Origin.Weight.credit TriggerKeys.keepFirst sc (.conjRight (.conjRight grade))
  have L := Support.Check.Origin.leftFact (Proof.conjLeft grade) credit stamp
  have R := Support.Check.Origin.rightFact (Proof.conjLeft (Proof.conjRight grade)) credit stamp
  have ev := Support.insertion (Δ := Δ) N s x
  have one := Support.Check.left (Support.Check.insertionRead w c 3 (ev.save y) room)
    (Support.Check.savedTag _ _ _ _ _)
  have two := Support.Check.right (Support.Check.insertionRead w c 4 ((ev.draw y (.numeral 2)).save y) room)
    (Support.Check.savedTag _ _ _ _ _)
  have prev : Proof Δ (valid N u tape log) :=
    draw x (.numeral 2) (fun h => nextKeep _ (nextKeep _ (stampKeep _ _ h))) old
  have first : Proof Δ (valid N v tape (firstLog N s x y log w c)) :=
    append (draw y (.numeral 2) (fun h => h) prev) one (Support.Check.Origin.admit w _ 3 L)
  exact append (draw y (.numeral 2) (fun h => h) first) two (Support.Check.Origin.admit w _ 4 R)

def collect (x : Term n) (old : Proof Δ (valid N s labels log))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (early : Proof Δ (Env.live (count s) (Env.obj w))) (sc : Proof Δ (fitsAt d c))
    (paid : Proof Δ (Internal.lower N (required (collectTarget a c)))) :
    Proof Δ (valid N (collected N s x) (collectionTape labels) (collectLog N s x log w a c)) := by
  have grade := collectionGrades paid
  have credit := Support.Check.Origin.Weight.credit TriggerKeys.swapFirst sc (.conjRight grade)
  have page := Support.Check.collect (Support.Check.collectionRead w a c
    ((Support.collection N s x).save x) room (Env.everyIndex early a)) (Support.Check.savedTag _ _ _ _ _)
  exact append (draw x (.numeral 2) (fun h => nextKeep _ (nextKeep _ h))
    (draw x (.numeral 4) (fun h => h) old)) page (Support.Check.Origin.admit w _ 5
      (Support.Check.Origin.collectionFact _ _ _ (.conjLeft grade) credit))

end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
