import TimeTravelZF.BoundaryTITransferLaunch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}

def base : Program 0 := Lowering.fixed 1 (.zero 0)
def step : Program 2 := Lowering.fixed 2 (.proj 1)
def program : Program 1 := .recNat base step
def numeral (i : Term n) := Term.unary program i

def zero : Proof Δ (.eq (numeral .zero) (tagTerm 1 .zero)) :=
  Proof.eqTrans (.equation (.recZero base step Fin.elim0))
    (fixedEq 1 (.equation (.zero Fin.elim0)))

def succ (i : Term n) : Proof Δ (.eq (numeral (.unary .succ i)) (tagTerm 2 (numeral i))) :=
  Proof.eqTrans (.equation (.recSucc base step Fin.elim0 i))
    (fixedEq 2 (.equation (.proj 1 (Fin.cases i (Fin.cases (numeral i) Fin.elim0)))))

def value (i w : Term n) := Formula.eq (Eval.atCode (numeral i) w) i

def valueZero (w : Term n) : Proof Δ (value .zero w) :=
  (mapTwo numberValue zero (.refl w)).eqTrans (Eval.zeroEq _ _)

def valueSucc {i w : Term n} (h : Proof Δ (value i w)) : Proof Δ (value (.unary .succ i) w) :=
  (mapTwo numberValue (succ i) (.refl w)).eqTrans ((Eval.succEq _ _).eqTrans (mapOne .succ h))

def projected (i w : Term n) := Formula.eq (.binary Partial.closeCode (numeral i) w) (tagTerm 0 i)

def projectedZero (w : Term n) : Proof Δ (projected .zero w) := by
  let ys : Fin 2 → Term n := Fin.cases .zero (Fin.cases w Fin.elim0)
  exact (mapTwo Partial.closeCode zero (.refl w)).eqTrans
    ((highEq protectSlot zeroSlot _ _).eqTrans (fixedEq 0 (.equation (.zero ys))))

def projectedSucc {i w : Term n} (h : Proof Δ (projected i w)) :
    Proof Δ (projected (.unary .succ i) w) :=
  (mapTwo Partial.closeCode (succ i) (.refl w)).eqTrans (Partial.succEq protectSlot zeroSlot (t := .lit i) h)

def law (i w : Term n) := Formula.conj (value i w) (projected i w)

def next {i w : Term n} (h : Proof Δ (law i w)) : Proof Δ (law (.unary .succ i) w) :=
  .conjIntro (valueSucc (.conjLeft h)) (projectedSucc (.conjRight h))

theorem substLaw {m : Nat} (σ : Fin n → Term m) (i w : Term n) :
    (law i w).subst σ = law (i.subst σ) (w.subst σ) := by
  simp only [law,value,Eval.atCode,numeral,projected,tagTerm,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.numeral,Term.subst_zero]

def all : Proof Δ (.all (.all (law (.var 0) (.var 1)))) := by
  let A := law (.var 0 : Term (n+2)) (.var 1)
  refine .allIntro (.induction A (.conj (.eq _ _) (.eq _ _)) ?_ ?_)
  · unfold A Formula.instantiate
    rw [substLaw]
    exact .conjIntro (valueZero (.var 0)) (projectedZero (.var 0))
  · unfold A atSuccessor
    rw [substLaw]
    exact .impIntro (next (i := .var 0) (w := .var 1) (.logical (.premise .zero)))

def evaluate (i w : Term n) : Proof Δ (law i w) := by
  have first : Proof Δ (.all (law (.var 0) (w.rename Fin.succ))) := by
    have hw := Proof.allElim w (all (Δ := Δ))
    unfold Formula.instantiate at hw
    rw [Formula.subst,substLaw] at hw
    exact hw
  have h := Proof.allElim i first
  unfold Formula.instantiate at h
  rw [substLaw] at h
  change Proof Δ (law i ((w.rename Fin.succ).subst (Fin.cases i Term.var))) at h
  rw [Term.subst_rename] at h
  change Proof Δ (law i (w.subst Term.var)) at h
  rw [Term.subst_var] at h
  exact h

def atFrame (i w : Term n) : Proof Δ (.eq (.binary numberAt w (numeral i)) i) :=
  (Env.numberEq _ _).eqTrans (.conjLeft (evaluate i (Env.nums w)))

def protect (d : Nat) (i w : Term n) :
    Proof Δ (.eq (project d w (numeral i)) (tagTerm 0 i)) :=
  .conjRight (evaluate i (request d (Env.nums w)))

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
