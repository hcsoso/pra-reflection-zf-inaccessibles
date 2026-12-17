import TimeTravelZF.CounterBinaryCode
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
namespace Binary
open Graph.Trace
open Numerals (moveContext moveScript)
open Conflict (subSlots subPattern subScript subCost litSlots)
variable {mul up : Bool} {m : Nat} {i j h : Term n}

namespace Code

theorem subLabels (σ : Fin m → Term n) (mul : Bool) (x y : Term m) :
    subSlots σ (labels mul x y) = labels mul (x.subst σ) (y.subst σ) := by
  funext j
  match j with
  | 0 | 1 => rfl
  | 2 | _+3 => cases mul <;> simp [subSlots,labels,eval,Term.subst_binary]

theorem subCounter (σ : Fin m → Term n) (mul up : Bool) (x y : Term m) :
    (claim mul up x y).subst σ = claim mul up (x.subst σ) (y.subst σ) := by
  rw [← raw,subPattern,subLabels,litSlots,raw]

def fits (mul up : Bool) (x y d : Term n) : Proof Δ (fitsAt d (claim mul up x y)) := by
  rw [← raw]
  exact Pattern.scope (labels mul x y) (bad mul up 0 1 2) (m := 0)
    (by cases mul <;> cases up <;> decide) (fun j h => False.elim (Nat.not_lt_zero j h))

def deeper (mul up : Bool) (x i g : Term n) :=
  TreeScan.push (claim mul up x i) (TreeScan.push (negCode (negCode (claim mul up x i))) g)

variable (mul up : Bool)
def bundle (p w g : Term n) := Term.binary .pairCode p (.binary .pairCode w g)
def backStep (j g z : Term n) :=
  deeper mul up (.unary .leftCode (.unary .rightCode z))
    (.binary .sub (.unary .leftCode z) (.unary .succ j)) g

def baseP := rightCode.apply₁ rightCode
def stepP := Test.term (backStep mul up (.var 0 : Term 3) (.var 1) (.var 2))
def path (j p w g : Term n) :=
  Term.binary (.recNat baseP (stepP mul up)) j (bundle p w g)
def atLevel (p w g i : Term n) := path mul up (.binary .sub p i) p w g

def root (p w g : Term n) : Proof Δ (.eq (atLevel mul up p w g p) g) := by
  let z := bundle p w g
  let xs : Fin 1 → Term n := Fin.cases z Fin.elim0
  have e := (unaryComp .rightCode .rightCode xs (pairFields.right (Γ := Δ) p (.binary .pairCode w g))).eqTrans
    (pairFields.right _ _)
  exact (mapTwo (.recNat baseP (stepP mul up)) (diffSelf _) (.refl z)).eqTrans
    ((recBase z baseP (stepP mul up)).eqTrans e)

def noEq (e : Proof Δ (.eq i j)) (h : Proof Δ (.eq w x)) (g : Term n) :
    Proof Δ (.eq (deeper mul up w i g) (deeper mul up x j g)) :=
  mapTwo .nodeCode (congr mul up h e) (mapTwo .nodeCode
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (congr mul up h e))) (.refl _))

def pathNext (j p w g : Term n) :
    Proof Δ (.eq (path mul up (.unary .succ j) p w g)
      (deeper mul up w (.binary .sub p (.unary .succ j)) (path mul up j p w g))) := by
  let z := bundle p w g
  let xs : Fin 3 → Term n := Fin.cases j (Fin.cases (path mul up j p w g) (Fin.cases z Fin.elim0))
  have e := Test.termEq (Δ := Δ) xs (backStep mul up (.var 0) (.var 1) (.var 2))
  simp only [backStep,deeper,negCode,TreeScan.push,Term.subst_binary,subCounter,Term.subst_unary,
    Term.subst_one,Term.subst] at e
  have pair := pairFields.right (Γ := Δ) p (.binary .pairCode w g)
  have left := pairFields.left (Γ := Δ) p (.binary .pairCode w g)
  have second := (mapOne .leftCode pair).eqTrans (pairFields.left _ _)
  exact (recStep j z baseP (stepP mul up)).eqTrans (e.eqTrans
    (noEq mul up (mapTwo .sub left (.refl _)) second _))

/-- Reversing the index makes the context in the recursive right
branch exactly the context in the induction hypothesis. -/
def levelEq (w g : Term n) (fit : Proof Δ (Internal.lower p (.unary .succ i))) :
    Proof Δ (.eq (atLevel mul up p w g i) (deeper mul up w i (atLevel mul up p w g (.unary .succ i)))) := by
  have gap := gapNext fit
  have e := (mapTwo .sub (.refl p) gap.symmEq).eqTrans (gapTwice (withinPrev fit))
  exact (mapTwo (.recNat baseP (stepP mul up)) gap (.refl (bundle p w g))).eqTrans
    ((pathNext mul up _ _ _ _).eqTrans (noEq mul up e (.refl w) _))


end Code
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
