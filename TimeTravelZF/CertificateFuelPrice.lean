import TimeTravelZF.CertificateFuelCode

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Fuel
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

variable {g p q : Term n}

open TreeScan.Travel.Funding (demand)
def certified (p : Program 2) (m e : Term n) := symbolOk .one (.binary p m e)
def fixedOk (t : Term 1) (m e : Term n) :
    Proof Δ (certified (Target.c (quote t)) m e) :=
  (mapTwo Symbol.valid (constantAt (quote t) (slots m e)) (.refl .one)).eqTrans
    (fixedSymbol (TreeScan.Travel.Inputs.Test.term t))

def allowanceOk (m e : Term n) : Proof Δ (certified allowance m e) := by
  let xs := slots m e
  have h := unaryComp numbers _ xs (Δ := Δ)
    (Proof.refl (.app (succ.apply₁ (succ.apply₁ (level.apply₂ (.proj 1) (.zero 2)))) xs))
  exact (mapTwo Symbol.valid h (.refl .one)).eqTrans (numbersOk _)

def addOk (l : Proof Δ (certified f a b)) (r : Proof Δ (certified k a b)) :
    Proof Δ (certified (addP f k) a b) := by
  let xs := slots a b
  have h : Proof Δ (.eq (.binary (addP f k) a b)
      (binary (program .add) (.binary f a b) (.binary k a b))) :=
    wrapAt 3 (wrapAt 2 (wrapAt (program .add) (pairAt (.refl (.app f xs))
      (pairAt (.refl (.app k xs)) (constantAt 0 xs)))))
  exact (mapTwo Symbol.valid h (.refl .one)).eqTrans (twoOk .add l r)

def priceOk (j : Nat) (m e : Term n) : Proof Δ (certified (price j) m e) :=
  addOk (fixedOk overhead m e) (addOk (addOk (fixedOk (demand arg) m e) (allowanceOk m e))
    (fixedOk (fixed j) m e))

def succOk (h : Proof Δ (expression w (.binary f a b))) :
    Proof Δ (expression w (.binary (Target.unary (program .succ) f) a b)) := by
  let xs := slots a b
  have v := wrapAt 1 (wrapAt 1 (wrapAt (program .succ)
    (pairAt (Proof.refl (Δ := Δ) (.app f xs)) (constantAt 0 xs))))
  exact moveExpr v (appOne .succ h)

def budgetOk (l : Proof Δ (certified f a b)) (lt : Proof Δ (lower w .one)) :
    Proof Δ (expression w (.binary (budgetP f) a b)) := by
  let xs := slots a b
  have z := (constantAt (Δ := Δ) (Coding.node 0 0) xs).eqTrans (nodeNumeral 0 0)
  have v := wrapAt 1 (wrapAt 1 (pairAt (.refl (.app f xs)) (pairAt z (constantAt 0 xs))))
  exact succOk (succOk (moveExpr v (applicationOk l (consArgs (variableOk lt) (nilArgs w)))))

def priceTerm (j : Nat) := Term.binary (budget j) (.var (n := 2) 0) (.var 1)
def priceProof (j : Nat) :
    Proof Uniform.hypotheses (expression Uniform.width (priceTerm j)) :=
  budgetOk (priceOk j _ _) (withinOf ((succAdd .zero (.var 0)).eqTrans (mapOne .succ (zeroAdd _))))

end TimeTravelZF.Arithmetic.Certificate.Fuel

namespace TimeTravelZF.Arithmetic.Certificate.Uniform
open PRLogic PRA Inaccessible.Induction

def funded (k : Nat) (a s t : Term 2) : HistoryPlan k := ⟨Fuel.priceTerm k, a, s, t⟩
def fundedGenerator (k : Nat) (a s t : Term 2) := (funded k a s t).generator

def fundedProof (k : Nat) (a s t : Term 2)
    (family : (funded k a s t).FamilyOk)
    (seed : (funded k a s t).First)
    (escape : (funded k a s t).Last) :
    Proof [] (unaryLaw (Checked.checker k) (atArity (Target.statement k))
      (fundedGenerator k a s t)) :=
  (funded k a s t).canonical (Fuel.priceProof k) family seed escape

end TimeTravelZF.Arithmetic.Certificate.Uniform