import TimeTravelZF.BookValue

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Eval
open Source.Quote Library.Encode
variable {w a b c d : Term n}
variable {ρ τ : Nat → Term n} {σ : Nat → Num}

def subst (t : Num) (ok : ∀ i, Proof Δ (.eq (interpret ρ (subTerm σ (.var i))) (τ i))) :
    Proof Δ (.eq (interpret ρ (subTerm σ t)) (interpret τ t)) := by
  match t with
  | .var i => exact ok i
  | .zero => exact .refl _
  | .succ t => exact mapOne .succ (subst t ok)
  | .add t u => exact mapTwo .add (subst t ok) (subst u ok)
  | .mul t u => exact mapTwo .mul (subst t ok) (subst u ok)
termination_by structural t

def congr (t : Num) (ok : ∀ i, Proof Δ (.eq (ρ i) (τ i))) :
    Proof Δ (.eq (interpret ρ t) (interpret τ t)) := by
  match t with
  | .var i => exact ok i
  | .zero => exact .refl _
  | .succ t => exact mapOne .succ (congr t ok)
  | .add t u => exact mapTwo .add (congr t ok) (congr u ok)
  | .mul t u => exact mapTwo .mul (congr t ok) (congr u ok)
termination_by structural t

def frame (w : Term n) := slots (Env.nums w)
def readHead (w a : Term n) :
    Proof Δ (.eq (frame (Env.extended true w a) 0) a) :=
  (Env.readMap (Proof.conjRight (Env.extendEq true w a)) .zero).eqTrans (Env.first _ _)

def readNext (w a : Term n) (i : Nat) :
    Proof Δ (.eq (frame (Env.extended true w a) (i+1)) (frame w i)) :=
  (Env.readMap (Proof.conjRight (Env.extendEq true w a)) (.numeral (i+1))).eqTrans (Env.next _ _ _)

def object (w a : Term n) (t : Num) :
    Proof Δ (.eq (interpret (frame (Env.extended false w a)) t) (interpret (frame w) t)) :=
  congr t (fun i => Env.readMap (Proof.conjRight (Env.extendEq false w a)) (.numeral i))

def shift (w a : Term n) (t : Num) :
    Proof Δ (.eq (interpret (frame (Env.extended true w a)) (subTerm nextVar t))
      (interpret (frame w) t)) :=
  subst t (readNext w a)

/-- The payload used by the machine is the actual value read in the
sending frame. Every old slot, including a default read, moves up one. -/
def instantiate (t u : Num) (eq : Proof Δ (.eq a (.binary numberAt w (val (num u))))) :
    Proof Δ (.eq (interpret (frame w) (subTerm (ZF.push u Signed.Term.var) t))
      (interpret (frame (Env.extended true w a)) t)) := by
  refine subst t ?_
  intro i
  cases i with
  | zero => exact (eq.eqTrans (frameEq w u)).symmEq.eqTrans (readHead _ _).symmEq
  | succ i => exact (readNext w a i).symmEq

def machineInstance (t u : Num) (eq : Proof Δ (.eq a (.binary numberAt w (val (num u))))) :
    Proof Δ (.eq (.binary numberAt w (val (num (subTerm (ZF.push u Signed.Term.var) t))))
      (.binary numberAt (Env.extended true w a) (val (num t)))) :=
  (frameEq _ _).eqTrans ((instantiate t u eq).eqTrans (frameEq _ _).symmEq)
end Eval
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
