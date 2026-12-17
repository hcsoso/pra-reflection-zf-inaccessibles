import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullGround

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
namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw
open SetLog (withSets)

def syntaxEq (C : ZF.Formula) :
    Builds Δ (fixedZF 2 C) (.numeral C.code) := by
  have e := Ground.binary (Δ := Δ) (fixedZF 2 C) 0 0
  rw [eval_fixedZF] at e
  exact e

def sourceKey (A : F) (key : Program 1) {a : Nat}
    (input : Proof Δ (.eq x (.numeral a)))
    (h : key.eval (Fin.cases a Fin.elim0) = formulaCode A) :
    Builds Δ (form A) (.unary key x) := by
  have e := Ground.binary (Δ := Δ) (form A) 0 0
  rw [eval_form] at e
  have v := Ground.unary (Δ := Δ) key a
  rw [h] at v
  exact e.eqTrans ((mapOne key input).eqTrans v).symmEq

def pairValue (a b : Nat) : Proof Δ (.eq (pair (.numeral a) (.numeral b)) (.numeral (Coding.pair a b))) := by
  have e := Ground.binary (Δ := Δ) .pairCode a b
  rw [eval_pairCode] at e
  exact e

def insertKey (i b : Nat) (C : ZF.Formula) :
    Builds Δ (form (Aux.insertAt i b C)) (insertTarget (.numeral i) (.numeral b) (.numeral C.code)) :=
  sourceKey _ _ ((mapTwo .pairCode (.refl _) (pairValue b C.code)).eqTrans
    (pairValue i _)) (TriggerKeys.eval_insertKey i b C)

def collectKey (a : Nat) (C : ZF.Formula) :
    Builds Δ (form (Aux.collect a C)) (collectTarget (.numeral a) (.numeral C.code)) :=
  sourceKey _ _ (pairValue a C.code) (TriggerKeys.eval_collectKey a C)

def scopeAt {C : ZF.Formula} (sc : C.Scoped o)
    (width : Proof Δ (Internal.lower d (.numeral o))) :
    Proof Δ (fitsAt d (.numeral C.code)) := by
  have e := Ground.binary (Δ := Δ) scopedZF o C.code
  rw [(eval_scopedZF o C.code).mpr ⟨C,rfl,sc⟩] at e
  have base : Proof Δ (fitsAt (.numeral o) (.numeral C.code)) :=
    liveEq e.symmEq (.succNotZero .zero)
  have v := toValue base
  exact liveEq (scopeOpen d _ _ (.refl _)).symmEq
    (scopedBy (needLive v) (extendBound (incBound width) (slotBound v)))

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
