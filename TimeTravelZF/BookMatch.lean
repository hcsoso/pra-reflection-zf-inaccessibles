import TimeTravelZF.BookUnder

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
def instMatch (e : Num) (eq : Proof Δ (.eq x (.binary numberAt w (val (num e))))) :
    Matches Δ 0 (Env.nums w) (Env.nums (Env.extended true w x)) (ZF.push e Signed.Term.var) := by
  intro i
  rw [allKnown]
  cases i with
  | zero =>
    exact .literal ((eq.eqTrans (Eval.frameEq w e)).symmEq.eqTrans (Eval.readHead w x).symmEq)
  | succ i => exact .literal (Eval.readNext w x i).symmEq

def liftMatch (w x : Term n) :
    Matches Δ 0 (Env.nums (Env.extended true w x)) (Env.nums w) nextVar := by
  intro i
  rw [allKnown]
  exact .literal (Eval.readNext w x i)

def descend (σ : Nat → Num) : Nat → Nat → Num
  | 0 => σ
  | d+1 => Aux.under (descend σ d)

def Matches.descendBy {σ : Nat → Num} (h : Matches Δ 0 a b σ) (d : Nat) :
    Matches Δ d a b (descend σ d) := by
  match d with
  | 0 => exact h
  | d+1 => exact (descendBy h d).more
termination_by structural d

def nestedInstance (d : Nat) (t e : Num) (eq : Proof Δ (.eq x (.binary numberAt w (val (num e))))) :
    Proof Δ (.eq (project d w (val (num (subTerm (descend (ZF.push e Signed.Term.var) d) t))))
      (.binary fillCode (project (d+1) w (val (num t))) (request d x))) :=
  ((instMatch e eq).descendBy d).term t |>.eqTrans (underBinder d x w t).symmEq

def nestedLift (d : Nat) (w x : Term n) (t : Num) :
    Proof Δ (.eq (project d (Env.extended true w x) (val (num (subTerm (descend nextVar d) t))))
      (project d w (val (num t)))) :=
  ((liftMatch w x).descendBy d).term t
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
