import TimeTravelZF.CertificateTupleOps

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TupleCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement
open Pattern (eval consEval)
open RootCut (four)
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)

def run (f : Program 1) := Program.recNat (.proj 0 : Program 1) (f.apply₁ (.proj 1))
def call (f : Program 1) (x : Nat) := f.eval (Fin.cases x Fin.elim0)
def loop (f : Program 1) (j x : Nat) := (run f).eval (two j x)
theorem advance (f : Program 1) (j x : Nat) :
    loop f (j+1) x = call f (loop f j x) := by
  rw [loop,run,recNext,app₁,Program.project,second₃]
  rfl
theorem enter (f : Program 1) (j x : Nat) :
    loop f (j+1) x = loop f j (call f x) := by
  induction j with
  | zero => exact advance _ 0 _
  | succ j ih => rw [advance f (j+1),ih,advance f j]

def params (j a g s : Nat) := node j (node a (node g s))
def save (i b g s : Nat) := node (node i (node b g)) s
def input (x : Term n) := cons .zero (first x)
def body (x : Term n) := Term.binary blocks (.unary .pred (first x)) (first (rest x))
def ctx (x : Term n) := first (rest (rest x))
def stack (x : Term n) := rest (rest (rest x))
def descend (x : Term n) :=
  cons (.unary .pred (first x)) (cons (first (rest x))
    (cons (build (input x) (body x) (ctx x))
      (cons (cons (input x) (cons (body x) (ctx x))) (stack x))))
def down := Test.term (descend (.var (n := 1) 0))

theorem predEval (ρ : Fin n → Nat) (x : Term n) :
    eval ρ (.unary .pred x) = eval ρ x - 1 := by
  change (pred.apply₁ (Test.term x)).eval ρ = _
  rw [app₁,eval_pred]; rfl

theorem binaryEval (ρ : Fin n → Nat) (u : Program 2) (x y : Term n) :
    eval ρ (.binary u x y) = u.eval (two (eval ρ x) (eval ρ y)) := rfl

theorem descendEval {ρ : Fin n → Nat} {x : Term n} {r : Nat} (i a g : Term r)
    (xs : List (Term r)) (s : Nat) (h : Reverse (i :: xs))
    (hx : eval ρ x = params (xs.length+1) (term a) (term g) s) :
    eval ρ (descend x) = params xs.length (term a)
      (term (Tuple.extendCtx i (bindRev a xs) g))
      (save (term i) (term (bindRev a xs)) (term g) s) := by
  have ei : eval ρ (input x) = term i := by
    rw [input,consEval,firstEval,hx,params,fstNode,(view h).1]
    rfl
  have eb : eval ρ (body x) = term (bindRev a xs) := by
    rw [body,binaryEval,predEval,firstEval,firstEval,restEval,hx,params,fstNode,sndNode,
      fstNode,Nat.add_sub_cancel,blocksEq a xs (view h).2]
  have eg : eval ρ (ctx x) = term g := by
    rw [ctx,firstEval,restEval,restEval,hx,params,sndNode,sndNode,fstNode]
  simp only [descend,consEval,buildEval ei eb eg,ei,eb,eg,stack,predEval,firstEval,
    restEval,hx,params,fstNode,sndNode,Nat.add_sub_cancel,save]

def history (a : Term n) : List (Term n) → Term n → Nat → Nat
  | [], _, s => s
  | i :: xs, g, s =>
    history a xs (Tuple.extendCtx i (bindRev a xs) g)
      (save (term i) (term (bindRev a xs)) (term g) s)

theorem callEq (t : Term 1) (x : Nat) :
    call (Test.term t) x = eval (Fin.cases x Fin.elim0) t := rfl

theorem downEq (a : Term n) (xs : List (Term n)) (g : Term n) (s : Nat) (h : Reverse xs) :
    loop down xs.length (params xs.length (term a) (term g) s) =
      params 0 (term a) (term (Tuple.finalCtx a xs g)) (history a xs g s) := by
  induction xs generalizing g s with
  | nil => rfl
  | cons i xs ih =>
    let j := params (xs.length+1) (term a) (term g) s
    have e : call down j = params xs.length (term a)
        (term (Tuple.extendCtx i (bindRev a xs) g))
        (save (term i) (term (bindRev a xs)) (term g) s) := by
      rw [down,callEq]
      exact descendEval i a g xs s h rfl
    rw [List.length_cons,enter,show call down (params (xs.length+1) (term a) (term g) s) = _ from e,ih _ _ (view h).2,history,Tuple.finalCtx]

end TimeTravelZF.Arithmetic.Certificate.TupleCode