import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularAgain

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

open ObjectWalk.Joint (mask marked maskPush)
open Cert.Vault.Correspondence (agreement)

def only (i : Nat) : Nat → Nat := fun _ => i

def bindingsFor (i : Nat) (y : Term n)
    (inside : Proof Δ (Inputs.inRange (Env.obj w) (.numeral i)))
    (point : Proof Δ (.eq (Facts.pt w (.numeral i)) a)) :
    ObjectLift.Bindings Δ (only i) (only 0) w (frame a y) := by
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (frame a y)))
  have actual := (Env.readMap reps .zero).eqTrans (Env.first _ _)
  have maskEq := (mapTwo (Lists.transform (.proj 1)) reps (.refl .one)).eqTrans (maskPush _ _)
  have present := (Env.readMap maskEq .zero).eqTrans (Env.first _ _)
  exact ⟨fun _ => point.eqTrans actual.symmEq,fun _ => (marked inside).eqTrans present.symmEq⟩

theorem minimalRename (i : Nat) : (Aux.minimal 0).rename (only i) = Aux.minimal i := rfl

def rebindWalk (i : Nat) (y : Term n)
    (inside : Proof Δ (Inputs.inRange (Env.obj w) (.numeral i)))
    (point : Proof Δ (.eq (Facts.pt w (.numeral i)) a))
    (walk : Proof Δ (ObjectWalk.Joint.valid f (val (form (Aux.minimal i))) s m (Env.obj w))) :
    Proof Δ (ObjectWalk.Joint.valid f goal s m (Env.obj (frame a y))) := by
  have step := ObjectLift.both (s := s) (m := m) (f := f) (Aux.minimal 0) (bindingsFor i y inside point)
  rw [minimalRename i, minimalRename 0] at step
  exact step walk

def changeCaller (i : Nat) (y : Term n)
    (inside : Proof Δ (Inputs.inRange (Env.obj w) (.numeral i)))
    (point : Proof Δ (.eq (Facts.pt w (.numeral i)) a))
    (code : Proof Δ (.eq h (val (form (Aux.minimal i)))))
    (call : Proof Δ (Track.caller N p s log f x t r v m h w (Env.obj w))) :
    Proof Δ (Track.caller N p s log f x t r v m goal (frame a y) (Env.obj (frame a y))) := by
  have rest := Proof.conjRight call
  have sig := Signature.objects (Δ := Δ) (Aux.minimal 0) (only i)
  rw [minimalRename] at sig
  have link := Links.join (Links.formulaEq code) (Signature.reverse sig)
  have num : Proof Δ (agreement w (frame a y) h goal) :=
    (Cert.Vault.Frozen.codeEq (w := w) (v := w) (.refl _) code).eqTrans
      ((Library.Partial.Walk.codeEq w (Aux.minimal i)).eqTrans
        (Library.Partial.Walk.codeEq (frame a y) (Aux.minimal 0)).symmEq)
  have walk := Track.Batch.changeRight code (Proof.conjRight (Proof.conjRight rest))
  exact .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft rest) link)
    (.conjIntro ((Proof.conjLeft (Proof.conjRight rest)).eqTrans num)
      (rebindWalk i y inside point walk)))

def denialEntry (labels tape : Term n)
    (call : Proof Δ (Track.caller N p s log f x t r v m h w (Env.obj w))) :
    Entry Δ labels tape N p s log w (neg h) x (Minimum.denialTree h x w t r m) :=
  ⟨TriggerDraw.denial (Minimum.fromCaller labels call),
    Tree.leaf (by decide) (inactive (j := 1) (by decide)),
    Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide))⟩

def changePayload (e : Proof Δ (.eq d x))
    (call : Proof Δ (Track.caller N p s log f x t r v m h w (Env.obj w))) :
    Proof Δ (Track.caller N p s log f d t r v m h w (Env.obj w)) :=
  .conjIntro (.conjIntro (Mixed.changePayload e (.conjLeft (.conjLeft call)))
    (.conjRight (.conjLeft call))) (.conjRight call)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
