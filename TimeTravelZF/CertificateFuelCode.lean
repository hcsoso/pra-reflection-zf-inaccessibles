import TimeTravelZF.CertificateFuelGrade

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

open Coding Stopping Inaccessible.Induction Inaccessible.Induction.Transfer.Funded
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TreeScan.Travel.Funding (depth demand required)
open Target (wrapP c)
def arg : Term 1 := .unary (.proj 0) (.var 0)
def overhead := Ordinary.bump 10 (Ordinary.twice (Ordinary.twice (depth arg)))
def fixed (k : Nat) : Term 1 := required (Inaccessible.Theory.Compile.asserted k.pred)

def addCode (x y : Nat) := node 3 (node 2 (node (program .add) (node x (node y 0))))
def addP (p q : Program 2) :=
  wrapP 3 (wrapP 2 (wrapP (program .add) (Target.pair p (Target.pair q (c 0)))))
def allowance := numbers.apply₁ (succ.apply₁ (succ.apply₁ (level.apply₂ (.proj 1) (.zero 2))))
def priceP (l r t : Nat) := addP (c l) (addP (addP (c r) allowance) (c t))
def price (k : Nat) := priceP (quote overhead) (quote (demand arg)) (quote (fixed k))

def budgetP (u : Program 2) :=
  Target.unary (program .succ) (Target.unary (program .succ)
    (wrapP 1 (wrapP 1 (Target.pair u (Target.pair (c (node 0 0)) (c 0))))))
def budget (k : Nat) := budgetP (price k)

theorem addEval (p q : Program 2) (ρ : Fin 2 → Nat) :
    (addP p q).eval ρ = addCode (p.eval ρ) (q.eval ρ) := by
  simp only [addP,Target.wrapEq,Target.pairEq,Target.cEq,addCode]

theorem allowanceEval (m : Nat) (A : Signed.Formula) :
    allowance.eval (two m A.code) =
      quote (.numeral (NumericBridge.Tower.grade A + 2)) := by
  rw [allowance,app₁,Symbol.succEval,Symbol.succEval,app₂,project,last₂,
    Symbol.zeroEval,levelEq,numbersEval]

theorem priceEval (m : Nat) (M : Model) (k : Nat) :
    (price k).eval (two m M.sentence.code) = program (M.fuel k) := by
  unfold price priceP
  rw [addEval,addEval,addEval,Target.cEq,Target.cEq,Target.cEq,allowanceEval]
  rfl

theorem budgetEval (m : Nat) (M : Model) (k : Nat) :
    (budget k).eval (two m M.sentence.code) =
      term (Launch.amount (.unary (M.fuel k) (.var (n := m+1) 0))) := by
  unfold budget budgetP
  rw [Target.unaryEq,Target.unaryEq,Target.wrapEq,Target.wrapEq,Target.pairEq,
    Target.pairEq,Target.cEq,Target.cEq,priceEval]
  rfl

end TimeTravelZF.Arithmetic.Certificate.Fuel