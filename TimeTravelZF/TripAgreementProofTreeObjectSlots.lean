import TimeTravelZF.TripAgreementProofTreeNumericSteps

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
namespace ObjectLift
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {σ τ : Nat → Nat}

/-- A syntactic slot either stays bound at its original index, or
both free indices read the same handle in their respective lists. -/
inductive Slot (Δ : List (Formula n)) (d y v : Term n) : Term n → Term n → Type where
  | bound {i : Term n} (lt : Proof Δ (upper i d)) : Slot Δ d y v i i
  | free {i j : Term n} (l : Proof Δ (Internal.lower i d)) (r : Proof Δ (Internal.lower j d))
      (eq : Proof Δ (.eq (Env.get y (Occurrence.index i d)) (Env.get v (Occurrence.index j d)))) :
      Slot Δ d y v i j

def Slot.next (h : Slot Δ d y v i j) :
    Slot Δ (.unary .succ d) y v (.unary .succ i) (.unary .succ j) := by
  cases h with
  | bound lt => exact .bound (toUpper (incBound (PairRange.strictBound lt)))
  | free l r eq =>
    exact .free (incBound l) (incBound r)
      ((mapTwo getDefault (.refl y) (subBoth _ _)).eqTrans
        (eq.eqTrans (mapTwo getDefault (.refl v) (subBoth _ _).symmEq)))

def Slot.move (h : Slot Δ d y v i j) (old : Proof Δ (matchesAt s d x y a i)) :
    Proof Δ (matchesAt s d x v a j) := by
  have rev := Occurrence.flip old
  apply Occurrence.flip
  cases h with
  | bound lt =>
    exact .conjIntro (.impIntro (PRA.under _ (.impElim (.conjLeft rev) lt)))
      (.impIntro (.absurd (incompatible assumeEq (PRA.under _ lt))))
  | free l r eq =>
    have edge := Proof.impElim (Proof.conjRight rev) l
    exact .conjIntro (.impIntro (.absurd (incompatible (PRA.under _ r) assumeEq)))
      (.impIntro (PRA.under _ (.conjIntro (.conjLeft edge) (Occurrence.transport eq (.refl _) (.conjRight edge)))))

def Reads (Δ : List (Formula n)) (σ τ : Nat → Nat) (y v : Term n) :=
  ∀ i, Proof Δ (.eq (Env.get y (.numeral (σ i))) (Env.get v (.numeral (τ i))))

def Slots (Δ : List (Formula n)) (σ τ : Nat → Nat) (d y v : Term n) :=
  ∀ i, Slot Δ d y v (.numeral (σ i)) (.numeral (τ i))

def start (h : Reads Δ σ τ y v) : Slots Δ σ τ .zero y v :=
  fun i => .free (fitOfGap (zeroAdd _)) (fitOfGap (zeroAdd _))
    ((mapTwo getDefault (.refl _) (subZero _)).eqTrans ((h i).eqTrans
      (mapTwo getDefault (.refl _) (subZero _).symmEq)))

def deeper (h : Slots Δ σ τ d y v) : Slots Δ (ZF.up σ) (ZF.up τ) (.unary .succ d) y v
  | 0 => .bound (upperOf (zeroAdd (.unary .succ d)))
  | i+1 => (h i).next

def extend (t : Term n) (h : Reads Δ σ τ y v) :
    Reads Δ (ZF.up σ) (ZF.up τ) (push t y) (push t v)
  | 0 => (Env.first _ _).eqTrans (Env.first _ _).symmEq
  | i+1 => (Env.next _ _ _).eqTrans ((h i).eqTrans (Env.next _ _ _).symmEq)

def rewriteReads (ey : Proof Δ (.eq y a)) (ev : Proof Δ (.eq v b)) (h : Reads Δ σ τ a b) :
    Reads Δ σ τ y v :=
  fun i => (mapTwo getDefault ey (.refl _)).eqTrans ((h i).eqTrans (mapTwo getDefault ev.symmEq (.refl _)))
end ObjectLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
