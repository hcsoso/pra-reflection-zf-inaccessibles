import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealCut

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

namespace Seal.State
variable {tape : Term n}

open Support (clock)
open Support.Check.Origin (leftHole rightHole colHole)

def trigger (x f w : Term n)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (joint : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (h : Proof Δ (state labels tape s log trees ctx xs cs)) :
    Proof Δ (state (Support.Check.Origin.next labels (.numeral 2)) (Support.Check.Origin.next tape (.numeral 2))
      (post N s x .zero) (Mixed.after N s x log f w) (snoc trees .zero) ctx xs cs) := by
  have after := plain h (Joint.book joint) (.conjLeft (Joint.guard joint)) x (.numeral 2) (Store.current old)
  let q := originAt N s x
  exact .conjIntro (sync after) (.conjIntro
    (ArchiveCheck.append (u := snd (Birth.roof N q)) f (count q) (Birth.fresh N q)
      .zero .zero w .zero .zero (saved after) (ArchiveCheck.reserve _ _ _) (Tree.empty _ _ _ _)) (active after))

def insertionRecords (tape : Term n) :=
  let step := fun t : Term n => Support.Check.Origin.next t (.numeral 2)
  step (step (step tape))

def insertion (x y c : Term n)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (h : Proof Δ (state labels tape s log trees ctx xs cs)) :
    let u := post N s x .zero
    let v := post N u y .zero
    let L := frameAt w (count s) (clock s) c 3 1
    let R := frameAt w (count s) (clock s) c 4 1
    let logL := Mixed.after N u y log (leftHole c) L
    let logR := Mixed.after N v y logL (rightHole c) R
    Proof Δ (state (Support.Check.Origin.insertionTape labels c (Env.obj w)) (insertionRecords tape)
      (post N v y .zero) logR (snoc (snoc trees .zero) .zero) ctx xs cs) := by
  have first := Store.advance x .one old
  let L := frameAt w (count s) (clock s) c 3 1
  have second := Store.trigger y (leftHole c) L first
  have g := TriggerDraw.stamp x c old joint
  have g' := TriggerDraw.trigger y (leftHole c) L first g
  have step := advance h (Joint.book joint) (.conjLeft (Joint.guard joint)) x (.numeral 2)
    (TriggerDraw.stampRise labels c (Env.obj w)) (blankRise tape _)
    (Support.Check.Origin.nextSize _ _ _ (sync h)) (Store.current old)
  have left := trigger y (leftHole c) L first g step
  exact trigger y _ _ second g' left

def collection (x a c : Term n)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (h : Proof Δ (state labels tape s log trees ctx xs cs)) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) (clock s) (pair a c) 5 5
    let log' := Mixed.after N u x log (colHole a c) fr
    Proof Δ (state (Support.Check.Origin.collectionTape labels) (Support.Check.Origin.collectionTape tape)
      (post N u x .zero) log' (snoc trees .zero) ctx xs cs) := by
  have g := Joint.advance joint x (.numeral 4) (Store.current old)
  exact trigger _ _ _ (Store.advance x (.numeral 3) old) g
    (plain h (Joint.book joint) (.conjLeft (Joint.guard joint)) x (.numeral 4) (Store.current old))


end Seal.State
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
