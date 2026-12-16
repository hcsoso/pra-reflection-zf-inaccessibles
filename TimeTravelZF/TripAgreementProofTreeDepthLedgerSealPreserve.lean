import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRules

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

namespace Seal
variable {tape bound e yes : Term n}
variable {dst more limit : Term n}

def mapAt {P Q : Formula n} (flagEq : Proof Δ (.eq a b)) (nameEq : Proof Δ (.eq c d))
    (h : Proof Δ (.imp (.eq a .zero) (.imp (.eq (hd c) .one) P)))
    (step : ∀ {A B : Formula n}, Proof (A :: B :: Δ) P → Proof (A :: B :: Δ) Q) :
    Proof Δ (.imp (.eq b .zero) (.imp (.eq (hd d) .one) Q)) := by
  let F := Formula.eq b .zero
  have first := Proof.impElim (PRA.under F h) ((PRA.under F flagEq).eqTrans assumeEq)
  exact .impIntro (.impIntro (step (.impElim (PRA.under _ first)
    ((PRA.under _ (PRA.under F (headEqOf nameEq))).eqTrans assumeEq))))

def preserve (P : Stay.Prefix s dst) (D : Directed s dst) (h : Proof Δ (check s tape bound x y e)) :
    Proof Δ (check dst tape bound x y e) := by
  have loc₀ := readLoc (Proof.conjLeft (Proof.conjRight h))
  have data := Proof.conjRight (Proof.conjRight h)
  have l := Proof.conjLeft (Proof.conjLeft data)
  have r := Proof.conjRight (Proof.conjLeft data)
  exact pack (.conjLeft h) (writeLoc ⟨P loc₀.key,P loc₀.mark,loc₀.shape⟩)
    (.conjIntro (.conjIntro (.conjLeft l) (D.edge (.conjRight l)))
      (.conjIntro (.conjLeft r) (D.edge (.conjRight r)))) (.conjRight data)

def stay (P : Stay.Prefix s dst) (D : Directed s dst) (E : Extends labels next)
    (T : Extends tape more) (lt : Proof Δ (Internal.lower limit bound))
    (sync : Proof Δ (Stay.synced labels s))
    (facts : Proof Δ (Facts.entry labels s w f x)) (h : Proof Δ (entry labels tape bound s w f x)) :
    Proof Δ (entry next more limit dst w f x) := by
  let A := Formula.eq (hd f) .one
  have pos := Proof.conjLeft (Proof.impElim (PRA.under A (Proof.conjLeft (Proof.conjRight facts))) assumeEq)
  have rel := Stay.rel P pos
  have fit := nameBound (PRA.under A (.conjLeft sync)) (PRA.under A (.conjRight sync)) pos
  have same := (Inputs.value (E (Inputs.available fit))).symmEq.eqTrans
    (mapTwo getDefault (.refl _) (Proof.conjRight rel))
  refine .impIntro (mapAt (.conjLeft rel) same (.impElim (PRA.under A h) assumeEq) ?_)
  intro B C old
  exact extend T (PRA.under B (PRA.under C (PRA.under A lt))) (preserve P D old)

def atEqual (eq : Proof Δ (.eq x y)) (h : Proof Δ (atImage s d i x)) :
    Proof Δ (atImage s d i y) := by
  have edge := Proof.conjRight h
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft edge)
    (.conjIntro (replaceBound (.refl _) (mapOne .succ eq) (.conjLeft (.conjRight edge)))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) eq.symmEq)).eqTrans
        (.conjRight (.conjRight edge)))))

def reindex (left : Proof Δ (.eq x i)) (right : Proof Δ (.eq y j)) (eq : Proof Δ (.eq e f))
    (h : Proof Δ (check s tape bound x y e)) : Proof Δ (check s tape bound i j f) := by
  have imgs := Proof.conjLeft (Proof.conjRight (Proof.conjRight h))
  exact pack (eq.symmEq.eqTrans (.conjLeft h)) (.conjLeft (.conjRight h))
    (.conjIntro (atEqual left (.conjLeft imgs)) (atEqual right (.conjRight imgs)))
    (.conjRight (.conjRight (.conjRight h)))

end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
