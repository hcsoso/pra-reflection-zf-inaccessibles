import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumResume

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
open Support.Check.Origin (next stampAt label insertionTape collectionTape leftHole rightHole colHole)

def append (x f w : Term n)
    (h : Proof Δ (checks labels N p (post N s x .zero) log stack trees ctx xs cs)) :
    Proof Δ (checks labels N p (post N s x .zero) (Mixed.after N s x log f w)
      (snoc stack .zero) (snoc trees .zero) ctx xs cs) := by
  let q := originAt N s x
  let u := snd (Birth.roof N q)
  have page := Color.slotMem (drawReserve (Δ := Δ) N s x .zero).page
  have guard := Joint.guard h
  have sound := Joint.sound h
  have base := Joint.book h
  have empty : Proof Δ (Guard.tail N p (post N s x .zero) log w u .zero .zero .zero) :=
    .conjIntro (Context.empty _ _ _ _ _) (Inspect.empty _)
  have g := Guard.append (ms := .zero) (Proof.conjLeft guard) empty
    f (count q) (Birth.fresh N q) .zero .zero .zero .zero
  have d := Deep.Saved.append f (count q) (Birth.fresh N q) .zero .zero w u .zero .zero
    (Proof.conjLeft sound) Deep.empty
  have a := Saved.append f (count q) (Birth.fresh N q) .zero .zero w .zero .zero
    (State.saved base) page (TreeCheck.empty _ _)
  exact .conjIntro (.conjIntro g (.conjRight guard))
    (.conjIntro (.conjIntro d (.conjRight sound))
      (.conjIntro (State.sync base) (.conjIntro (State.boards base)
        (.conjIntro a (State.active base)))))

def trigger (x f w : Term n)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs)) :
    Proof Δ (checks (Support.Check.Origin.next labels (.numeral 2)) N p (post N s x .zero)
      (Mixed.after N s x log f w) (snoc stack .zero) (snoc trees .zero) ctx xs cs) :=
  append x f w (Joint.advance joint x (.numeral 2) (Store.current old))

def stampRise (labels c a : Term n) :
    Extends (rise labels) (rise (stampAt labels c a)) := by
  have e : rise (stampAt labels c a) = stampAt (rise labels) (rise c) (rise a) := by
    simp only [stampAt,Support.Check.Origin.pad,Support.Check.Origin.label,tagTerm,pair,snoc,push,rise,Term.numeral,
      Term.rename_binary,Term.rename_unary,Term.rename_zero,Term.rename_one]
  intro Γ i x h
  rw [e]
  exact Support.Check.Origin.stampKeep _ _ h

def stamp (x c : Term n)
    (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs)) :
    Proof Δ (checks (stampAt labels c (Env.obj w)) N p (post N s x .zero) log stack trees ctx xs cs) := by
  have rows := Store.current old
  have book := Joint.book joint
  have len := Support.Check.Origin.stampSize N x c (Env.obj w) (State.sync book)
  exact .conjIntro (Guard.advance _ _ (Joint.guard joint) rows) (.conjIntro (Joint.sound joint)
    (State.advance book x (.numeral 2) (stampRise _ _ _) len (.conjLeft (Joint.guard joint)) rows))

end TriggerDraw

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
