import TimeTravelZF.TripAgreementProofTreeDepthLedgerLevel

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

/-- Label 1 is reserved for the existing insertion record. -/
def bank : Term n := tagTerm 2 .zero
def row (k : Term n) := tagTerm 3 k
def listTag (x : Term n) := Formula.eq (hd x) (.numeral 1)

def edge (flag mark x : Term n) :=
  Formula.imp (.eq flag .zero)
    (.conj (.imp (.eq (hd mark) (.numeral 2)) (listTag x))
      (.imp (.eq (hd mark) (.numeral 3))
        (.conj (listTag x) (Internal.lower (tl mark) (.unary .succ (Row.level x))))))

def roof (mark x : Term n) : Proof Δ (edge .one mark x) :=
  .impIntro (.absurd (.impElim (.succNotZero .zero) assumeEq))

def sealedEdge (flag c xs x : Term n) :
    Proof Δ (edge flag (Support.Check.Origin.label c xs) x) :=
  .impIntro (.conjIntro (inactive (by decide)) (inactive (by decide)))

def bankEdge (h : Proof Δ (listTag x)) : Proof Δ (edge .zero bank x) :=
  .impIntro (.conjIntro (.impIntro (PRA.under _ (PRA.under _ h))) (inactive (by decide)))

def rowEdge (h : Proof Δ (listTag x))
    (lt : Proof Δ (Internal.lower k (.unary .succ (Row.level x)))) :
    Proof Δ (edge .zero (row k) x) := by
  have b := replaceBound (tailEq (.numeral 3) k).symmEq (.refl _) lt
  exact .impIntro (.conjIntro (inactive (by decide))
    (.impIntro (PRA.under _ (PRA.under _ (.conjIntro h b)))))

def atBank (h : Proof Δ (edge .zero bank x)) : Proof Δ (listTag x) :=
  .impElim (.conjLeft (.impElim h (.refl _))) (headEq _ _)

def atRow (h : Proof Δ (edge .zero (row k) x)) :
    Proof Δ (.conj (listTag x) (Internal.lower k (.unary .succ (Row.level x)))) := by
  have e := Proof.impElim (Proof.conjRight (Proof.impElim h (.refl _))) (headEq _ _)
  exact .conjIntro (.conjLeft e) (replaceBound (tailEq _ _) (.refl _) (.conjRight e))

def transport (flagEq : Proof Δ (.eq flag a)) (markEq : Proof Δ (.eq mark b))
    (tag : Proof Δ (.eq (hd y) (hd x)))
    (level : ∀ {Γ : List (Formula n)}, Proof Γ (listTag x) → Proof Γ (.eq (Row.level y) (Row.level x)))
    (h : Proof Δ (edge flag mark x)) : Proof Δ (edge a b y) := by
  let P := Formula.eq a .zero
  have prior := Proof.impElim (PRA.under P h) ((PRA.under P flagEq).eqTrans assumeEq)
  have e := PRA.under P (mapOne .leftCode (mapOne .pred markEq))
  refine .impIntro (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · exact (PRA.under _ (PRA.under P tag)).eqTrans
      (.impElim (PRA.under _ (.conjLeft prior)) ((PRA.under _ e).eqTrans assumeEq))
  · let Q := Formula.eq (hd b) (.numeral 3)
    have old := Proof.impElim (PRA.under Q (Proof.conjRight prior)) ((PRA.under Q e).eqTrans assumeEq)
    exact .conjIntro ((PRA.under Q (PRA.under P tag)).eqTrans (.conjLeft old))
      (replaceBound (PRA.under Q (PRA.under P (tailEqOf markEq)))
        (mapOne .succ (level (.conjLeft old)).symmEq) (.conjRight old))

def send (k : Term n) (h : Proof Δ (edge flag mark x)) :
    Proof Δ (edge flag mark (.binary sendCode x k)) :=
  transport (.refl _) (.refl _) (Atomic.sendHead x k) (fun a => sendLevel k a) h

def change (e : Proof Δ (.eq flag a)) (d : Proof Δ (.eq mark b)) (h : Proof Δ (edge flag mark x)) :
    Proof Δ (edge a b x) :=
  transport e d (.refl _) (fun _ => .refl _) h

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
