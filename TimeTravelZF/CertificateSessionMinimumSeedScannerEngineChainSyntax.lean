import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainBase
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.Script
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel (pair fst snd)
open Translation (split)
open SeedDescent.DepthFold (Check run reads leafEq bothEq binderEq unaryEq doubleEq singleEq six)
open TimeTravelZF.Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm scopeValue)
variable {n r : Nat} {Δ : List (Formula n)}
variable {m d a b x y p q t : Term n} {f : Program 2}
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
set_option pp.maxSteps 110

def paired (j : Fin 12) := j.val < 3 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 9
instance (j : Fin 12) : Decidable (paired j) := by unfold paired; infer_instance

def payload (j : Fin 12) (x y : Term n) := if paired j then pair x y else x
def item (j : Fin 12) (x y : Term n) := cons (.numeral j.val) (payload j x y)
def need (c : Check) (j : Fin 12) (m d x y p q : Term n) :=
  if j.val < 8 then Formula.eq .zero .zero else if j.val = 9 then
    Formula.conj (c.accepts m d x p) (c.accepts m d y q)
  else c.accepts m (if j.val = 11 then .unary .succ d else d) x p

def guard (c : Check) (j : Fin 12) :=
  Formula.conj (valid (SeedDescent.room (.var (n := 6) 0) (.var 1)) (item j (.var 2) (.var 3)))
    (need c j (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))

structure Cell (c : Check) (j : Fin 12) where
  code : Term 6
  correct : Proof [guard c j] (c.accepts (.var 0) (.var 1) (item j (.var 2) (.var 3)) code)

variable {c : Check} {j : Fin 12}

def Cell.use (b : Cell c j) (ok : Proof Δ (valid (SeedDescent.room m d) (item j x y)))
    (h : Proof Δ (need c j m d x y p q)) :
    Proof Δ (c.accepts m d (item j x y) (b.code.subst (six m d x y p q))) := by
  have a := PRA.Specialize.closed (Δ := Δ) (six m d x y p q)
    (show Proof [] (.imp (guard c j) (c.accepts (.var 0) (.var 1) (item j (.var 2) (.var 3)) b.code))
      from .impIntro b.correct)
  simp only [guard,need,item,payload,Formula.subst,Check.sub,valid,Bounds.valid,Bounds.fitsWidth,
    nonzeroTerm,scopeValue,Formula.neg,SeedDescent.room,fst,pair,cons,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_ternary,Term.subst_one,Pattern.substNum,apply_ite (Formula.subst _),apply_ite (Term.subst _)] at a
  exact a.impElim (.conjIntro ok h)

def Cell.branch (b : Cell c j) :=
  let u := SeedDescent.DepthFold.single b.code
  let v := SeedDescent.DepthFold.double b.code
  if j.val < 8 then SeedDescent.DepthFold.leaf (if paired j then v else u)
  else if j.val = 9 then SeedDescent.DepthFold.both v
  else if j.val = 11 then SeedDescent.DepthFold.binder u
  else SeedDescent.DepthFold.unary u

def lhs (s : Program 2) (j : Fin 12) (m d x y : Term n) :=
  if j.val < 8 then payload j x y
  else run s m (if j.val = 11 then .unary .succ d else d) x

def rhs (s : Program 2) (j : Fin 12) (m d x y : Term n) :=
  if j.val = 9 then run s m d y else payload j x y

def Cell.read (b : Cell c j) (s : Program 2) (m d x y : Term n) :
    Proof Δ (SeedDescent.DepthFold.reads s m d (item j x y) b.branch
      (b.code.subst (six m d x (if paired j then y else x) (lhs s j m d x y) (rhs s j m d x y)))) := by
  let u := SeedDescent.DepthFold.single b.code
  let v := SeedDescent.DepthFold.double b.code
  by_cases small : j.val < 8
  · by_cases two : paired j
    · simp only [item,payload,Cell.branch,lhs,rhs,ite_eq_left small,ite_eq_left two,ite_eq_right (show j.val ≠ 9 by omega)]
      exact (leafEq v s m d _ (pair x y)).eqTrans (doubleEq _ _ _ _ _ _ _)
    · simp only [item,payload,Cell.branch,lhs,rhs,ite_eq_left small,ite_eq_right two,ite_eq_right (show j.val ≠ 9 by omega)]
      exact (leafEq u s m d _ x).eqTrans (singleEq _ _ _ _ _ _)
  by_cases join : j.val = 9
  · have e : j = 9 := Fin.ext join
    subst j
    exact (bothEq v s m d _ x y).eqTrans (doubleEq _ _ _ _ _ _ _)
  by_cases last : j.val = 11
  · have e : j = 11 := Fin.ext last
    subst j
    exact (binderEq u s m d _ x).eqTrans (singleEq _ _ _ _ _ _)
  · have one : ¬ paired j := by unfold paired; omega
    simp only [item,payload,Cell.branch,lhs,rhs,ite_eq_right small,ite_eq_right one,ite_eq_right join,ite_eq_right last]
    exact (unaryEq u s m d _ x).eqTrans (singleEq _ _ _ _ _ _)
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.Script
