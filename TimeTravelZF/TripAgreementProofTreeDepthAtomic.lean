import TimeTravelZF.TripAgreementProofTreeDepthPage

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

namespace Atomic

/-- Only an unsealed membership argument is read as a list. -/
def safe (s f x : Term n) :=
  let slots := Row.slots (count s) x
  Formula.conj (.imp (.eq (hd f) (.numeral 1)) (.imp (.eq (hd x) (.numeral 1)) slots))
    (.conj (.imp (.eq (hd f) (.numeral 3)) slots)
      (.conj (.imp (.eq (hd f) (.numeral 4)) (Bank.safe s x))
        (.imp (.eq (hd f) (.numeral 5)) slots)))

def member (ok : Proof Δ (safe s (tagTerm 1 f) x))
    (openTag : Proof Δ (.eq (hd x) (.numeral 1))) : Proof Δ (Row.slots (count s) x) :=
  .impElim (.impElim (.conjLeft ok) (headEq _ _)) openTag

def roof (ok : Proof Δ (safe s (tagTerm 3 f) x)) : Proof Δ (Row.slots (count s) x) :=
  .impElim (.conjLeft (.conjRight ok)) (headEq _ _)

def bank (ok : Proof Δ (safe s (tagTerm 4 f) x)) : Proof Δ (Bank.safe s x) :=
  .impElim (.conjLeft (.conjRight (.conjRight ok))) (headEq _ _)

def row (ok : Proof Δ (safe s (tagTerm 5 f) x)) : Proof Δ (Row.slots (count s) x) :=
  .impElim (.conjRight (.conjRight (.conjRight ok))) (headEq _ _)

def sendHead (x k : Term n) : Proof Δ (.eq (hd (.binary sendCode x k)) (hd x)) := by
  let ys := input x (.binary (paramTable Env.sendStep) x k) k
  have i : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have aux (body : Program 3)
      (h : Proof Δ (.eq (.binary sendCode x k)
        (.app (nodeCode.apply₂ (leftCode.apply₁ (pred.apply₁ (.proj 0))) body) ys))) :
      Proof Δ (.eq (hd (.binary sendCode x k)) (hd x)) := by
    have e := h.eqTrans (binaryComp .nodeCode _ body ys (firstEq i) (.refl _))
    exact (mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _)
  exact aux _ (courseEquation Env.sendStep x k)

structure Map (s t x y : Term n) where
  tag : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (hd y) (hd x))
  slots : ∀ {Γ : List (Formula n)}, Proof Γ (Row.slots (count s) x) → Proof Γ (Row.slots (count t) y)
  bank : ∀ {Γ : List (Formula n)}, Proof Γ (Bank.safe s x) → Proof Γ (Bank.safe t y)

def transfer (M : Map s t x y) (e : Proof Δ (.eq (hd g) (hd f))) (ok : Proof Δ (safe s f x)) :
    Proof Δ (safe t g y) := by
  refine .conjIntro (.impIntro (.impIntro ?_))
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))
  · have h := Proof.impElim (PRA.under (.eq (hd g) (.numeral 1)) (Proof.conjLeft ok))
      ((PRA.under _ e.symmEq).eqTrans assumeEq)
    exact M.slots (.impElim (PRA.under _ h) (M.tag.symmEq.eqTrans assumeEq))
  · exact M.slots (.impElim (PRA.under _ (.conjLeft (.conjRight ok)))
      ((PRA.under _ e.symmEq).eqTrans assumeEq))
  · exact M.bank (.impElim (PRA.under _ (.conjLeft (.conjRight (.conjRight ok))))
      ((PRA.under _ e.symmEq).eqTrans assumeEq))
  · exact M.slots (.impElim (PRA.under _ (.conjRight (.conjRight (.conjRight ok))))
      ((PRA.under _ e.symmEq).eqTrans assumeEq))

def keep (E : Extension s t) (ok : Proof Δ (safe s f x)) : Proof Δ (safe t f x) :=
  transfer ⟨.refl _, E.slots, E.bank⟩ (.refl _) ok

def send (a d u v k z : Term n) (ok : Proof Δ (safe s f x)) :
    Proof Δ (safe (result s a d u v k z) f (.binary sendCode x (width u))) :=
  transfer ⟨sendHead _ _, Row.paste _ _ _ _ _ _, Bank.send _ _ _ _ _ _⟩ (.refl _) ok

def change (e : Proof Δ (Links.compatible g f)) (ok : Proof Δ (safe s f x)) :
    Proof Δ (safe s g x) :=
  transfer ⟨.refl _, fun h => h, fun h => h⟩ (.conjLeft (Links.weak e)) ok
end Atomic
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
