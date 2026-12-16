import TimeTravelZF.TripAgreementTrackInstruction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex
variable {ctx xs ann refs pc arg : Term n}

/-- A single index ties the denial to its three parallel scanner lists. -/
def pending (N p s log ctx xs ann refs i f x t r w m g y q : Term n) :=
  Formula.conj (Travel.slot ctx i (neg g))
    (.conj (Travel.slot xs i x) (.conj (Travel.slot ann i t)
      (.conj (Travel.slot refs i r) (caller N p s log f x t r w m g y q))))

def enter (ctx xs ann refs : Term n) (ok : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (pending N p s log (push (neg g) ctx) (push x xs) (push t ann) (push r refs)
      .zero f x t r w m g y q) :=
  .conjIntro (lookupFirst _ _) (.conjIntro (lookupFirst _ _) (.conjIntro (lookupFirst _ _)
    (.conjIntro (lookupFirst _ _) ok)))

def behind (a : Term n) (ok : Proof Δ (Travel.slot xs i x)) :
    Proof Δ (Travel.slot (push a xs) (.unary .succ i) x) :=
  (lookupSame (dropCons _ _ _)).eqTrans ok

def pushPending (a b c d : Term n)
    (ok : Proof Δ (pending N p s log ctx xs ann refs i f x t r w m g y q)) :
    Proof Δ (pending N p s log (push a ctx) (push b xs) (push c ann) (push d refs)
      (.unary .succ i) f x t r w m g y q) := by
  have A := Proof.conjRight ok
  have B := Proof.conjRight A
  have C := Proof.conjRight B
  exact .conjIntro (behind a (.conjLeft ok)) (.conjIntro (behind b (.conjLeft A))
    (.conjIntro (behind c (.conjLeft B)) (.conjIntro (behind d (.conjLeft C)) (.conjRight C))))

/-- Restriction reads the first match, even if other copies have the same formula. -/
def restrictPending (idx : Proof Δ (Travel.slot h i (neg g)))
    (ok : Proof Δ (pending N p s log ctx xs ann refs (pos ctx (neg g)) f x t r w m g y q)) :
    Proof Δ (pending N p s log h (Reindex.subset ctx h xs) (Reindex.subset ctx h ann) (Reindex.subset ctx h refs)
      i f x t r w m g y q) := by
  have A := Proof.conjRight ok
  have B := Proof.conjRight A
  have C := Proof.conjRight B
  exact .conjIntro idx (.conjIntro (atSlot idx (.conjLeft A))
    (.conjIntro (atSlot idx (.conjLeft B)) (.conjIntro (atSlot idx (.conjLeft C)) (.conjRight C))))

def atHead (ctx xs ann refs : Term n) (ok : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (pending N p s log (push (neg g) ctx) (push x xs) (push t ann) (push r refs)
      (pos (push (neg g) ctx) (neg g)) f x t r w m g y q) := by
  have e := posHit (Δ := Δ) ctx (neg g)
  exact .conjIntro (foundHead ctx (.refl _))
    (.conjIntro ((mapTwo Lists.lookup (.refl _) e).eqTrans (lookupFirst _ _))
    (.conjIntro ((mapTwo Lists.lookup (.refl _) e).eqTrans (lookupFirst _ _))
    (.conjIntro ((mapTwo Lists.lookup (.refl _) e).eqTrans (lookupFirst _ _)) ok)))
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
