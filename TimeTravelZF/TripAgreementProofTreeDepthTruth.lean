import TimeTravelZF.TripAgreementProofTreeGuardCalc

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

namespace Truth
open Library.Partial.Walk (code opened)
open Cert.Vault.Correspondence (agreement)

/-- The comparison already used at a return closes number terms.
At depth zero each operand of a numerical atom is a tagged literal. -/
def fact (z : Term n) :=
  Formula.conj (.imp (.eq (hd z) (.numeral 6)) (.eq (tl (lhs z)) (tl (rhs z))))
    (.imp (.eq (hd z) (.numeral 7)) (Internal.lower (tl (rhs z)) (.unary .succ (tl (lhs z)))))

def holds (w f : Term n) := fact (code w f)
def value (w : Term n) (a : Num) := Term.binary numberAt w (val (num a))
def literal (a : Term n) := tagTerm 0 a
def cmp (j : Nat) (a b : Term n) := joinCode j (literal a) (literal b)

def change (e : Proof Δ (.eq z t)) (h : Proof Δ (fact z)) : Proof Δ (fact t) := by
  have head := mapOne .leftCode (mapOne .pred e)
  have body := mapOne .rightCode (mapOne .pred e)
  have l := mapOne .rightCode (mapOne .pred (mapOne .leftCode body))
  have r := mapOne .rightCode (mapOne .pred (mapOne .rightCode body))
  refine .conjIntro (.impIntro ?_) (.impIntro ?_)
  · exact (PRA.under _ l.symmEq).eqTrans
      ((Proof.impElim (PRA.under _ (.conjLeft h)) ((PRA.under _ head).eqTrans assumeEq)).eqTrans
        (PRA.under _ r))
  · exact replaceBound (PRA.under _ r) (mapOne .succ (PRA.under _ l))
      (.impElim (PRA.under _ (.conjRight h)) ((PRA.under _ head).eqTrans assumeEq))

def transfer (link : Proof Δ (agreement w v f g)) (h : Proof Δ (holds w f)) :
    Proof Δ (holds v g) := change link h

def L (j : Nat) (a b : Term n) : Proof Δ (.eq (tl (lhs (cmp j a b))) a) :=
  (mapOne .rightCode (mapOne .pred (leftField j (literal a) (literal b)))).eqTrans (tailEq _ _)
def right (j : Nat) (a b : Term n) : Proof Δ (.eq (tl (rhs (cmp j a b))) b) :=
  (mapOne .rightCode (mapOne .pred (rightField j (literal a) (literal b)))).eqTrans (tailEq _ _)

def equal (e : Proof Δ (.eq a b)) : Proof Δ (fact (cmp 6 a b)) :=
  .conjIntro (.impIntro (PRA.under _ ((L 6 a b).eqTrans (e.eqTrans (right 6 a b).symmEq))))
    (inactive (by decide))

def strict (e : Proof Δ (Internal.lower b (.unary .succ a))) : Proof Δ (fact (cmp 7 a b)) :=
  .conjIntro (inactive (by decide)) (.impIntro (PRA.under _
    (replaceBound (right 7 a b).symmEq (mapOne .succ (L 7 a b).symmEq) e)))

def readEq (h : Proof Δ (fact (cmp 6 a b))) : Proof Δ (.eq a b) :=
  (L 6 a b).symmEq.eqTrans ((Proof.impElim (.conjLeft h) (headEq _ _)).eqTrans (right 6 a b))

def readLt (h : Proof Δ (fact (cmp 7 a b))) : Proof Δ (Internal.lower b (.unary .succ a)) :=
  replaceBound (right 7 a b) (mapOne .succ (L 7 a b)) (.impElim (.conjRight h) (headEq _ _))

def closeEq (w : Term n) (a b : Num) :
    Proof Δ (.eq (code w (val (form (.numEq a b)))) (cmp 6 (value w a) (value w b))) :=
  (Library.Partial.Walk.codeEq w _).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (Library.Partial.known w a) (Library.Partial.known w b)))

def closeLt (w : Term n) (a b : Num) :
    Proof Δ (.eq (code w (val (form (.lt a b)))) (cmp 7 (value w a) (value w b))) :=
  (Library.Partial.Walk.codeEq w _).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (Library.Partial.known w a) (Library.Partial.known w b)))

def equation {a b : Num} (e : Proof Δ (.eq (value w a) (value w b))) :
    Proof Δ (holds w (val (form (.numEq a b)))) :=
  change (closeEq w a b).symmEq (equal e)

def less {a b : Num} (e : Proof Δ (Internal.lower (value w b) (.unary .succ (value w a)))) :
    Proof Δ (holds w (val (form (.lt a b)))) :=
  change (closeLt w a b).symmEq (strict e)
end Truth
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
