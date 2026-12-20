import TimeTravelZF.CertificateEquationArgs

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base.Equations
open PRLogic Program Stopping Coding Scan.MP
open Aux.Replay.Numeric.Internal (gate)

def lhsTerm : P := .proj 0
def index : P := .proj 1
def arity := first lhsTerm
def fn := lhs (second lhsTerm)
def xs := rhs (second lhsTerm)
def arg := lhs xs
def rest := rhs xs
def sub := rhs fn
def prev := lhs (rhs (rhs (rhs arg)))
def literal := term (Term.zero : Term 0)
def compRow := rows.apply₂ (rhs (rhs sub)) (stack arity xs)
def compose := applyP (lhs sub) (lhs (rhs sub)) compRow
def atZero := gate arg (constNat 2 literal) (applyP (pred.apply₁ arity) (lhs sub) rest)
def selfCall := applyP arity fn (stack prev rest)
def atNext := gate arg (successor prev) (applyP (succ.apply₁ arity) (rhs sub)
  (stack prev (stack selfCall rest)))

def given (symbol rule : Nat) (r other : P) :=
  ifZero.apply₃ (expect index (constNat 2 rule)) other
    (gate (lhs fn) (constNat 2 symbol) r)
def result := gate (lhs lhsTerm) yes
  (given 0 0 (constNat 2 literal)
  (given 2 1 (lhs (drop.apply₂ sub xs))
  (given 3 2 compose (given 4 3 atZero (given 4 4 atNext (.zero 2))))))

def R (x j : Nat) := result.eval (two x j)
def cut (a : Nat) := fstN (sndN (sndN (sndN a)))
def nextCode (n f xs : Nat) :=
  let z := cut (fstN xs)
  let prev := applyCode n f (node z (sndN xs))
  applyCode (n+1) (sndN (sndN f)) (node z (node prev (sndN xs)))

theorem givenEval (x j i k : Nat) (r other : P) :
    (given i k r other).eval (two x j) =
      if j = k then
        (if fstN (fn.eval (two x j)) = i then r.eval (two x j) else 0)
      else other.eval (two x j) := by
  rw [given,app₃,eval_ifZero,expect,Scan.gateValue,Scan.gateValue,yes,
    eval_constNat,eval_constNat,eval_constNat,index,project,last₂,lhsValue]
  by_cases h : j = k <;> simp [h]

theorem rejectVar (i j : Nat) : R (node 0 i) j = 0 := by
  rw [R,result,Scan.gateValue,lhsValue,lhsTerm,project,first₂,fstNode,yes,eval_constNat]
  rfl

def outcome (n f vs j : Nat) :=
  let tag := fstN f
  let g := sndN f
  if j = 0 then (if tag = 0 then literal else 0)
  else if j = 1 then (if tag = 2 then pick g vs else 0)
  else if j = 2 then (if tag = 3 then
    applyCode (fstN g) (fstN (sndN g)) (mapped n vs (sndN (sndN g))) else 0)
  else if j = 3 then (if tag = 4 then
    (if fstN vs = literal then applyCode (n-1) (fstN g) (sndN vs) else 0) else 0)
  else if j = 4 then (if tag = 4 then
    (if fstN vs = TI.unaryApp (program .succ) (cut (fstN vs)) then nextCode n f vs else 0)
      else 0)
  else 0

theorem resultApp (n f vs j : Nat) : R (applyCode n f vs) j = outcome n f vs j := by
  unfold R result
  rw [Scan.gateValue]
  simp only [givenEval,atZero,atNext,Scan.gateValue,successorValue,compose,applyValue,
    compRow,selfCall,stackValue,app₂,app₁,eval_pred,
    prev,sub,arg,rest,arity,xs,fn,first,second,lhsTerm,lhsValue,rhsValue,yes,
    project,first₂,eval_constNat,Symbol.zeroEval,applyCode,sndNode,fstNode,↓reduceIte]
  rfl

end TimeTravelZF.Arithmetic.Certificate.Base.Equations