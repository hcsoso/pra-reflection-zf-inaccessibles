import TimeTravelZF.TripAgreementProofTreeDepthLedgerCycle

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

/-- Read the strict premise of row introduction from the actual checked
context, then use it at the level named by the first premise. -/
def up {a b : Num} (checked : Proof Δ (Truth.checked w ctx xs cs))
    (same : Builds Δ (Encode.env Γ) ctx) (hit : F.lt b a ∈ Γ)
    (top : Proof Δ (Subject.valid labels s i x (Truth.value w a))) :
    let k := Truth.value w b
    let point := Row.selected k x
    Proof Δ (.conj (Member.valid labels s point i (tagTerm 1 (Row.retained k x)))
      (Subject.valid labels s point (tagTerm 1 (Row.suffix k x)) k)) :=
  Member.earlier top (Truth.comparison checked same hit)

def equalRow {a b : Num} {e : Aux.Equation} (checked : Proof Δ (Truth.checked w ctx xs cs))
    (same : Builds Δ (Encode.env Γ) ctx) (yes : e.check Γ a b = true)
    (top : Proof Δ (Subject.valid labels s i x (Truth.value w a))) :
    Proof Δ (Subject.valid labels s i x (Truth.value w b)) :=
  Subject.change (.refl _) (.refl _) (Truth.readEq (Truth.change (Truth.closeEq w a b)
    (Truth.calculation checked same yes))) top

def headValue (w x : Term n) :
    Proof Δ (.eq (Truth.value (Env.extended true w (Row.level x)) (.var 0)) (Row.level x)) :=
  (Library.Eval.frameEq _ (.var 0)).eqTrans (Library.Eval.readHead _ _)

def underNumber (h : Proof Δ (Payload.valid labels s (Env.get (Env.obj w) i) x)) :
    let v := Env.extended true w (Row.level x)
    Proof Δ (Subject.valid labels s (Env.get (Env.obj v) i) (Row.chain x) (Truth.value v (.var 0))) :=
  Subject.change (Env.readMap (Proof.conjLeft (Env.extendEq true w (Row.level x))) i).symmEq
    (.refl _) (headValue w x).symmEq (.conjRight h)

def fromBank (tag : Proof Δ (tagged labels s j bank))
    (h : Proof Δ (Member.valid labels s (Env.get (Env.obj w) i) j x)) :
    let v := Env.extended true w (Row.level x)
    Proof Δ (Subject.valid labels s (Env.get (Env.obj v) i) (Row.chain x) (Truth.value v (.var 0))) :=
  underNumber (Member.bankRead tag h)

def fromRow {a : Num} (top : Proof Δ (Subject.valid labels s j y (Truth.value w a)))
    (h : Proof Δ (Member.valid labels s (Env.get (Env.obj w) i) j x)) :
    let v := Env.extended true w (Row.level x)
    Proof Δ (.conj (Truth.entry v (Row.below (val (num a))) Calc.unit)
      (Subject.valid labels s (Env.get (Env.obj v) i) (Row.chain x) (Truth.value v (.var 0)))) := by
  have pair := Member.rowRead (Subject.tag top) h
  exact .conjIntro (Deep.belowEntry (.conjRight pair)) (underNumber (.conjLeft pair))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
