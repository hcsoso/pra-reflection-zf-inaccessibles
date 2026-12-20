import TimeTravelZF.CertificateGroupOps

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.GroupCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer
open TreeScan hiding enter ctx
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement
open Pattern (eval consEval)
open RootCut (four)
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)
open TupleCode (loop advance enter first rest firstEval restEval params save run runEval
  binaryEval call callEq predEval fourEval)
open EmbeddedCode (sameP sameValue matrixValue leastValue)
variable {m : Nat}
open TupleCode (ctx stack zeroEval packParams)
open Lowering

def dec (x : Term n) := Term.unary .pred (first x)
def input (x : Term n) := Term.unary argP (dec x)
def row (x : Term n) := Term.binary rows (dec x) (first (rest x))
def descend (x : Term n) :=
  cons (dec x) (cons (first (rest x))
    (cons (operation deny (row x) (ctx x) (row x) (ctx x))
      (cons (cons (input x) (cons (row x) (ctx x))) (stack x))))
def down := Test.term (descend (.var (n := 1) 0))
def parts (A : Signed.Formula) (m j : Nat) := Assemble.all (Reflection.variables m) (body A m) j

theorem descendEval {ρ : Fin n → Nat} {x : Term n} (A : Signed.Formula) (g : Term (m+1))
    (j s : Nat) (h : j < m)
    (hx : eval ρ x = params (j+1) (term (body A m)) (term g) s) :
    eval ρ (descend x) = params j (term (body A m))
      (term (deniedCtx (parts A m j) g))
      (save (term (Assemble.arg (Reflection.variables m) j)) (term (parts A m j)) (term g) s) := by
  have d : eval ρ (dec x) = j := by rw [dec,predEval,firstEval,hx,params,fstNode,Nat.add_sub_cancel]
  have ei : eval ρ (input x) = term (Assemble.arg (Reflection.variables m) j) := by
    rw [input,unaryEval,d,argValue h]
  have eb : eval ρ (row x) = term (parts A m j) := by
    rw [row,binaryEval,d,firstEval,restEval,hx,params,sndNode,fstNode,rowsEq _ _ (Nat.le_of_lt h)]
    rfl
  have eg : eval ρ (ctx x) = term g := by
    rw [ctx,firstEval,restEval,restEval,hx,params,sndNode,sndNode,fstNode]
  simp only [descend,consEval,denyEq eb eg,ei,eb,eg,stack,d,firstEval,
    restEval,hx,params,fstNode,sndNode,save]

def endCtx (A : Signed.Formula) : Nat → Term (m+1) → Term (m+1)
  | 0, g => g
  | j+1, g => endCtx A j (deniedCtx (parts A m j) g)
def history (A : Signed.Formula) : Nat → Term (m+1) → Nat → Nat
  | 0, _, s => s
  | j+1, g, s =>
    history A j (deniedCtx (parts A m j) g)
      (save (term (Assemble.arg (Reflection.variables m) j)) (term (parts A m j)) (term g) s)

theorem downEq (A : Signed.Formula) (g : Term (m+1)) (j s : Nat) (h : j ≤ m) :
    loop down j (params j (term (body A m)) (term g) s) =
      params 0 (term (body A m)) (term (endCtx A j g)) (history A j g s) := by
  induction j generalizing g s with
  | zero => rfl
  | succ j ih =>
    have e : call down (params (j+1) (term (body A m)) (term g) s) = params j (term (body A m))
        (term (deniedCtx (parts A m j) g))
        (save (term (Assemble.arg (Reflection.variables m) j)) (term (parts A m j)) (term g) s) := by
      rw [down,callEq]
      exact descendEval A g j s h rfl
    rw [enter,e,ih _ _ (Nat.le_of_succ_le h),history,endCtx]

end TimeTravelZF.Arithmetic.Certificate.GroupCode