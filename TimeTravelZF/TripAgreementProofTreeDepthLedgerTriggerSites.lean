import TimeTravelZF.TripAgreementProofTreeDepthLedgerTriggerChecks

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

namespace TriggerDraw
open Support (clock)
open Support.Check.Origin (stampAt insertionTape collectionTape leftHole rightHole colHole)

open Minimum.Build (destinations)

def register (s x : Term n) (old : Proof Δ (destinations (withMinimum gate) log))
    (paid : Proof Δ (Internal.lower N (required f)))
    (ok : Proof Δ (Mixed.guarded gate w (Mixed.entryAt N s x log f w))) :
    Proof Δ (destinations (withMinimum gate) (Mixed.after N s x log f w)) := by
  let q := originAt N s x
  have bound := replaceBound (Birth.freshCredit N q).symmEq (Proof.refl _) paid
  have accept := Minimum.Gate.fallbackPass Minimum.Gate.catalog (Proof.conjRight ok)
  have decision := (fundingTest _ (size log) f (count q) (Birth.fresh N q)
    .zero .zero w (snd (Birth.roof N q)) .zero .zero .zero .zero).intro bound accept
  exact .conjIntro (Depth.special (.conjLeft old) (.conjIntro (.conjLeft ok) decision))
    (originsSpecial _ _ _ _ _ _ _ _ _ _ (.conjRight old))

def admits (gate : Program 1) (tag offset : Nat) (f data : Term n) :=
  ∀ (N s x log w i j : Term n),
    Proof Δ (.eq (.unary gate (Mixed.entryAt N s x log f (frameAt w i j data tag offset))) .one)

def issue (s x w i j : Term n) {tag offset : Nat}
    (old : Proof Δ (destinations (withMinimum gate) log))
    (paid : Proof Δ (Internal.lower N (required f)))
    (ok : admits (Δ := Δ) gate tag offset f d) :
    Proof Δ (destinations (withMinimum gate)
      (Mixed.after N s x log f (frameAt w i j d tag offset))) :=
  register s x old paid (.conjIntro (savedLive _ _ _ (nodeLive _ _)) (ok _ _ _ _ _ _ _))

def insertSites (s x y w : Term n)
    (old : Proof Δ (destinations (withMinimum gate) log))
    (paid : Proof Δ (Internal.lower N (required (.unary TriggerKeys.insertKey (pair i (pair b c))))))
    (left : admits (Δ := Δ) gate 3 1 (leftHole c) c)
    (right : admits (Δ := Δ) gate 4 1 (rightHole c) c) :
    let u := post N s x .zero
    let v := post N u y .zero
    let L := frameAt w (count s) (clock s) c 3 1
    let R := frameAt w (count s) (clock s) c 4 1
    let logL := Mixed.after N u y log (leftHole c) L
    Proof Δ (destinations (withMinimum gate) (Mixed.after N v y logL (rightHole c) R)) := by
  have grades := Support.Check.Origin.insertGrades paid
  have first := issue (post N s x .zero) y w (count s) (clock s) old (Proof.conjLeft grades) left
  exact issue _ _ _ _ _ first (.conjLeft (.conjRight grades)) right

def collectSites (s x w : Term n)
    (old : Proof Δ (destinations (withMinimum gate) log))
    (paid : Proof Δ (Internal.lower N (required (.unary TriggerKeys.collectKey (pair a c)))))
    (ok : admits (Δ := Δ) gate 5 5 (colHole a c) (pair a c)) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) (clock s) (pair a c) 5 5
    Proof Δ (destinations (withMinimum gate) (Mixed.after N u x log (colHole a c) fr)) :=
  issue _ _ _ _ _ old (.conjLeft (Support.Check.Origin.collectionGrades paid)) ok

end TriggerDraw

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
