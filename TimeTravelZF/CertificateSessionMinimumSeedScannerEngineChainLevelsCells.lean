import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainLevelsMachine
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.TwoLevels
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Translation (split lhsLt rhsLt)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
variable {n : Nat} {Δ : List (Formula n)}
variable {o m d x y z i t : Term n} {s f g : Program 2}
set_option maxHeartbeats 650000

open SeedDescent.DepthFold (Check six depth level smaller)
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.term Test.termEq)
set_option maxRecDepth 8000
set_option pp.maxSteps 100

open Arity.Script (item paired payload)
open TimeTravelZF.Aux.Replay.Numeric.Internal.Script.Scan (scopeValue nonzeroTerm)
variable {p q : Term n}

def accepts (c : Check) (m d o x p : Term n) := c.accepts m d (WidthScan.key x o) p
def need (c : Check) (j : Fin 12) (m d o x y p q : Term n) :=
  if j.val < 8 then Formula.eq .zero .zero else if j.val = 9 then
    Formula.conj (accepts c m d o x p) (accepts c m d o y q)
  else accepts c m (if j.val = 11 then .unary .succ d else d) (if j.val = 10 then .unary .succ o else o) x p
def guard (c : Check) (j : Fin 12) :=
  Formula.conj (valid (room (.var (n := 7) 0) (.var 1)) (item j (.var 3) (.var 4)))
    (need c j (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
structure Cell (c : Check) (j : Fin 12) where
  code : Term 7
  correct : Proof [guard c j] (accepts c (.var 0) (.var 1) (.var 2) (item j (.var 3) (.var 4)) code)

variable {c : Check} {j : Fin 12}
def Cell.use (b : Cell c j) (ok : Proof Δ (valid (room m d) (item j x y)))
    (h : Proof Δ (need c j m d o x y p q)) :
    Proof Δ (accepts c m d o (item j x y) (b.code.subst (seven m d o x y p q))) := by
  have a := PRA.Specialize.closed (Δ := Δ) (seven m d o x y p q)
    (show Proof [] (.imp (guard c j) (accepts c (.var 0) (.var 1) (.var 2) (item j (.var 3) (.var 4)) b.code))
      from .impIntro b.correct)
  simp only [guard,need,item,Arity.Script.payload,Formula.subst,Check.sub,valid,Bounds.valid,Bounds.fitsWidth,
    accepts,WidthScan.key,WidthScan.reserve,TreeScan.Travel.plus,nonzeroTerm,scopeValue,Formula.neg,room,fst,pair,cons,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_ternary,Term.subst_one,Pattern.substNum,
    apply_ite (Formula.subst _),apply_ite (Term.subst _)] at a
  exact a.impElim (.conjIntro ok h)

def Cell.branch (b : Cell c j) :=
  if j.val < 8 then
    if paired j then emit b.code left right raw raw else emit b.code raw raw raw raw
  else if j.val = 9 then emit b.code left right (child left idx depth) (child right idx depth)
  else if j.val = 10 then emit b.code raw raw (child raw (succ.apply₁ idx) depth) raw
  else if j.val = 11 then emit b.code raw raw (child raw idx (succ.apply₁ depth)) raw
  else emit b.code raw raw (child raw idx depth) raw

def lhs (s : Program 2) (j : Fin 12) (m d o x y : Term n) :=
  if j.val < 8 then Arity.Script.payload j x y
  else run s m (if j.val = 11 then .unary .succ d else d) (if j.val = 10 then .unary .succ o else o) x
def rhs (s : Program 2) (j : Fin 12) (m d o x y : Term n) :=
  if j.val = 9 then run s m d o y else Arity.Script.payload j x y

def Cell.read (b : Cell c j) (s : Program 2) (m d o x y : Term n) :
    Proof Δ (reads s m d o (item j x y) b.branch
      (b.code.subst (seven m d o x (if paired j then y else x) (lhs s j m d o x y) (rhs s j m d o x y)))) := by
  by_cases small : j.val < 8
  · by_cases two : paired j
    · simp only [item,Arity.Script.payload,Cell.branch,lhs,rhs,ite_eq_left small,ite_eq_left two,ite_eq_right (show j.val ≠ 9 by omega)]
      exact emitAt b.code (s := s) (m := m) (d := d) (o := o) (leftVal _ _ _ _ _ _ _) (rightVal _ _ _ _ _ _ _) (tailAt _ _ _ _ _ _) (tailAt _ _ _ _ _ _)
    · simp only [item,Arity.Script.payload,Cell.branch,lhs,rhs,ite_eq_left small,ite_eq_right two,ite_eq_right (show j.val ≠ 9 by omega)]
      exact emitAt b.code (s := s) (m := m) (d := d) (o := o) (tailAt _ _ _ _ _ _) (tailAt _ _ _ _ _ _) (tailAt _ _ _ _ _ _) (tailAt _ _ _ _ _ _)
  by_cases join : j.val = 9
  · have e : j = 9 := Fin.ext join
    subst j
    exact emitAt b.code (s := s) (m := m) (d := d) (o := o) (leftVal _ _ _ _ _ _ _) (rightVal _ _ _ _ _ _ _) (leftAt _ _ _ _ _ _ _) (rightAt _ _ _ _ _ _ _)
  by_cases obj : j.val = 10
  · have e : j = 10 := Fin.ext obj
    subst j
    exact emitAt b.code (s := s) (m := m) (d := d) (o := o) (tailAt _ _ _ _ _ _) (tailAt _ _ _ _ _ _) (objChild _ _ _ _ _ _) (tailAt _ _ _ _ _ _)
  by_cases last : j.val = 11
  · have e : j = 11 := Fin.ext last
    subst j
    exact emitAt b.code (s := s) (m := m) (d := d) (o := o) (tailAt _ _ _ _ _ _) (tailAt _ _ _ _ _ _) (numChild _ _ _ _ _ _) (tailAt _ _ _ _ _ _)
  · have e : j = 8 := Fin.ext (by change j.val = 8; omega)
    subst j
    exact emitAt b.code (s := s) (m := m) (d := d) (o := o) (tailAt _ _ _ _ _ _) (tailAt _ _ _ _ _ _) (unaryAt _ _ _ _ _ _) (tailAt _ _ _ _ _ _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Arity.TwoLevels
