import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularBirth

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

def firstTwo : Nat → Nat | 0 => 0 | _+1 => 1
def swapSlots (i : Nat) : Nat → Nat | 0 => i+1 | _+1 => 0

theorem renameFirst : (Aux.rawOverlap 0 1).rename firstTwo = Aux.rawOverlap 0 1 := rfl
theorem renameSwap (i : Nat) :
    (Aux.rawOverlap 0 1).rename (swapSlots i) = Aux.rawOverlap (i+1) 0 := rfl

def exchange (i : Nat) (y : Term n)
    (valid : Proof Δ (Inputs.inRange (Env.obj w) (.numeral i))) :
    ObjectLift.Bindings Δ firstTwo (swapSlots i)
      (frame (Facts.pt w (.numeral i)) y) (Env.extended false w y) := by
  let a := Facts.pt w (.numeral i)
  have src := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (frame a y)))
  have dst := Proof.conjLeft (Env.extendEq (Δ := Δ) false w y)
  have sm := (mapTwo (Lists.transform (.proj 1)) src (.refl .one)).eqTrans (maskPush _ _)
  have dm := (mapTwo (Lists.transform (.proj 1)) dst (.refl .one)).eqTrans (maskPush _ _)
  constructor
  · intro j
    cases j with
    | zero =>
      exact ((Env.readMap src .zero).eqTrans (Env.first _ _)).eqTrans
        ((Env.readMap dst (.numeral (i+1))).eqTrans (Env.next _ _ (.numeral i))).symmEq
    | succ _ =>
      exact ((Env.readMap src .one).eqTrans ((Env.next _ _ .zero).eqTrans
        (Env.first _ _))).eqTrans ((Env.readMap dst .zero).eqTrans (Env.first _ _)).symmEq
  · intro j
    cases j with
    | zero =>
      exact ((Env.readMap sm .zero).eqTrans (Env.first _ _)).eqTrans
        ((Env.readMap dm (.numeral (i+1))).eqTrans
          ((Env.next _ _ (.numeral i)).eqTrans (marked valid))).symmEq
    | succ _ =>
      exact (marked (inside (secondSlot a y))).eqTrans
        ((Env.readMap dm .zero).eqTrans (Env.first _ _)).symmEq

def overlapEq (i : Nat) : Builds Δ (form (Aux.rawOverlap (i+1) 0)) (overlap (.numeral i)) := by
  have j := numeralEquation (Δ := Δ) Encode.args (i+1+1)
  have e := j.eqTrans ((numeralSum (i+1) 1).symmEq.eqTrans
    (mapTwo .add (numeralSum i 1).symmEq (.refl _)))
  exact Encode.tag 10 (Encode.tag 9 (Encode.join (Encode.tag 1 (Encode.join Encode.zero e))
    (Encode.tag 1 (Encode.join Encode.zero (numeralEquation Encode.args 1)))))

def outgoing (i : Nat) (valid : Proof Δ (Inputs.inRange (Env.obj w) (.numeral i)))
    (stored : Proof Δ (Track.holds N p s log question x t r
      (frame (Facts.pt w (.numeral i)) y) (Env.obj (frame (Facts.pt w (.numeral i)) y))))
    (init : Proof Δ (ObjectWalk.Mixed.initialized s t (frame (Facts.pt w (.numeral i)) y))) :
    let v := Env.extended false w y
    let z := frame (Facts.pt w (.numeral i)) y
    Proof Δ (Track.caller N p s log question x t r z (Env.obj z)
      (overlap (.numeral i)) v (Env.obj v)) := by
  let v := Env.extended false w y
  let z := frame (Facts.pt w (.numeral i)) y
  have step := ObjectLift.both (s := s) (m := Env.obj z) (f := question)
    (Aux.rawOverlap 0 1) (exchange i y valid)
  rw [renameFirst, renameSwap] at step
  have walk := Track.Batch.changeRight (overlapEq i) (step (selfWalk init))
  have sig := Signature.objects (Δ := Δ) (Aux.rawOverlap 0 1) (swapSlots i)
  rw [renameSwap] at sig
  have num : Proof Δ (agreement z v question (overlap (.numeral i))) :=
    (Library.Partial.Walk.codeEq z (Aux.rawOverlap 0 1)).eqTrans
      ((Library.Partial.Walk.codeEq v (Aux.rawOverlap (i+1) 0)).symmEq.eqTrans
        (Cert.Vault.Frozen.codeEq (w := v) (v := v) (.refl _) (overlapEq i)))
  exact .conjIntro stored (.conjIntro (Links.join sig (Links.formulaEq (overlapEq i)))
    (.conjIntro num walk))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
