import TimeTravelZF.ReplaceCriterion

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Replace
open Script.Scan Lowering ZF.Bisimulation Witness
open Source.Family (atom pairP uniqueP functionalP outputP imageP hitP boundP filterP)
open Source.Schema (selectP relationP prepend)
open Separate (Change lifting opening)
open Transfer (atMap)
local notation "C" => Source.Matrix.cons

variable {a b d k x y : Term n} {xs : Fin 2 → Term n}
variable {s p g u v f h : Program 2} {q : Program 3}
variable {c j l m : Nat} {σ : Nat → Nat}

open Separate (Renders membership equivalence implication existsP)
open Program.Schema (memP eqP)
def inputs (a k : Term n) : Fin 2 → Term n := Fin.cases a (Fin.cases k Fin.elim0)

def allRendered {t : Program 1} (e : Proof Δ (Renders a xs t p)) :
    Proof Δ (Renders a xs (Program.Schema.allP t) (fixed 8 (fixed 10 (fixed 8 p)))) :=
  Separate.negative (existsP (Separate.negative e))

def equal (a : Term n) (xs : Fin 2 → Term n) (i j : Nat) :
    Proof Δ (Renders a xs (eqP i j) (atom (sameAt i j)).p) := by
  let ys : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact (mapOne (Source.render templates) (fixedEq 0 (binaryComp .pairCode _ _ ys
    (numeralEquation ys i) (numeralEquation ys j)))).eqTrans (Ax.quoteAtom xs 0 (by decide) i j).symmEq

def denied := ( (functionalP 0 1).imp (Source.Family.imageP 0 1).ex ).neg.p

def statement (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (rendered (negCode (.unary Close.rep a))) (.app denied xs)) := by
  have prem := allRendered (implication (membership a xs 0 1)
    (existsP (Separate.join (Fusion.replacementMatrix 1 0 1 sc e)
      (allRendered (implication (Fusion.replacementMatrix 2 0 2 sc e) (equal a xs 0 1))))))
  have img := existsP (allRendered (equivalence (membership a xs 0 1)
    (existsP (Separate.join (membership a xs 0 3) (Fusion.replacementMatrix 0 1 2 sc e)))))
  exact (renderNeg _).eqTrans (fixedEq 8 (implication prem img).symmEq).symmEq

def outputEq (sc : Proof Δ (fitsAt (Ax.limit 8 k) a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Renders (condition a) xs (Program.Schema.matrix Program.Schema.sepIndex)
      (outputP 0 3 4).p) := by
  have h := (Fusion.readMatrix (Δ := Δ) Program.Schema.sepIndex (condition a))
  have r := (renderExists (Δ := Δ) (filterBody a)).eqTrans
    (mapTwo .nodeCode (.refl _) (renderJoin _ _))
  have mem := Ax.quoteAtom (Δ := Δ) xs 1 (by decide) 0 4
  have target := fixedEq 10 (Separate.joined mem (Transfer.pair 0 1 5 sc e))
  have fit := conditionScope sc
  exact (mapOne (Source.render templates) (h.eqTrans
    ((Fusion.separation fit).eqTrans (underCriterion sc)))).eqTrans (r.eqTrans target.symmEq)

def filterEq (sc : Proof Δ (fitsAt (Ax.limit 8 k) a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (rendered (negCode (.unary Close.sep (condition a)))) (.app filterP.ex.neg.p xs)) := by
  have h := existsP (allRendered (equivalence (membership (condition a) xs 0 1)
    (Separate.join (membership (condition a) xs 0 2) (outputEq sc e))))
  exact (renderNeg _).eqTrans (fixedEq 8 h.symmEq).symmEq

def filterChecked (extra : Program 3) (sc : Proof Δ (fitsAt (Ax.limit 8 k) a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) (r : Proof Δ (.eq (.app (.proj 1) xs) k)) :
    Proof Δ (Checked (Separate.scanWith extra) xs (Source.Family.filterWith Source.Family.separationBase)
      (Source.Schema.single filterP.ex.neg.p)) := by
  have raw := Separate.separationBase extra (.unary .succ k) (condition a) (conditionScope sc)
  have ctx := Close.singletonEq (filterEq sc e).symmEq
  exact Close.rawMove (binaryComp Source.Family.separationBase _ _ xs (criterionEq e)
    (unaryComp .succ _ xs r)) ctx raw

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
