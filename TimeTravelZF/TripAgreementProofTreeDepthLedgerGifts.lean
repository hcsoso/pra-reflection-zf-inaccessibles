import TimeTravelZF.TripAgreementProofTreeDepthLedgerUp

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

def newPoint (w i : Term n) : Proof Δ (.eq (Facts.pt (Env.extended false w i) (tl (tagTerm 3 .zero))) i) :=
  (mapTwo getDefault (.conjLeft (Env.extendEq false w i)) (tailEq _ _)).eqTrans (Env.first _ _)

def ceilingFlag (N s x : Term n) :
    Proof Δ (.eq (flagAt (output N s x .one) (plus (count s) .one)) .one) := by
  let u := loop N (mid N s x .one) .zero
  have e := loopNext (Δ := Δ) N (mid N s x .one) .zero
  have len : Proof Δ (.eq (count u) (plus (count s) .one)) :=
    (mapOne Lists.size (mapOne .leftCode (mapOne .rightCode (loopZero _ _)))).eqTrans
      ((growIns.widthEq .one (beginIns N s x .one)).eqTrans
        (mapTwo .add (mapOne Lists.size (prepareDots _ _ _ _)) (.refl _)))
  have hit := (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode e)) len.symmEq).eqTrans
    (newSlot _ _ _)
  exact (mapOne .leftCode (Inputs.value hit)).eqTrans (freshFlag _ _)

def roofTree (labels N s g w a b : Term n) :
    Proof Δ (TreeCheck.ok labels (Reindex.board N g s) (roofProof w a b (count s))) := by
  have e := newPoint (Δ := Δ) w (plus (count s) .one)
  have pos := replaceBound (.refl _) (mapOne .succ e.symmEq) (Proof.conjLeft (roofSelf N s g))
  have flag := (Proof.conjLeft (reflex (Reindex.board N g s) e)).eqTrans (ceilingFlag _ _ _)
  exact TreeCheck.object (TreeCheck.combine
    (TreeCheck.leaf (by decide) (.conjIntro (inactive (by decide)) <| .conjIntro (inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ (.conjIntro pos flag)))
        (.conjIntro (inactive (by decide)) (inactive (by decide))))))
    (TreeCheck.combine
      (TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
      (TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))))

def bankStart (N g w : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s))) :
    Proof Δ (TreeCheck.ok (bankLabels labels) (Multi.bankBoard N s g) (bankProof w (count s))) := by
  let i := plus (count s) (.numeral 6)
  have e := (mapTwo getDefault (Proof.conjLeft (Env.extendEq (Δ := Δ) false w i))
    (tailEq (.numeral 4) .zero)).eqTrans (Env.first _ _)
  have pos := replaceBound (.refl _) (mapOne .succ e.symmEq) (Proof.conjLeft (bankSelf N s g))
  have tag := moveTag (reflex _ e.symmEq) (bankTop N g sync)
  exact TreeCheck.object (TreeCheck.leaf (by decide) (.conjIntro (inactive (by decide)) <| .conjIntro (inactive (by decide))
    (.conjIntro (inactive (by decide)) (.conjIntro (.impIntro (PRA.under _ (.conjIntro pos tag)))
      (inactive (by decide))))))

def secondBank (labels : Term n) :
    Extends (rise (Support.Check.Origin.next labels (.numeral 3))) (rise (bankLabels labels)) := by
  intro Γ i x h
  have e : rise (bankLabels labels) = Support.Check.Origin.pad
      (snoc (rise (Support.Check.Origin.next labels (.numeral 3))) bank) .one := by
    simp only [bankLabels,Support.Check.Origin.pad,snoc,push,bank,tagTerm,rise,Term.rename_binary,
      Term.rename_one,Term.rename_zero,Term.numeral,Term.rename_unary]
  rw [e]
  exact Support.Check.Origin.padKeep _ (Birth.keep _ h)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
