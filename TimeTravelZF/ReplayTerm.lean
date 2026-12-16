import TimeTravelZF.AuxSyntax

/-! Constants are actual numbers. Indices stand only for variables still
under binders. Each operation evaluates when its arguments become known. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open ZF

inductive Expr where
  | bound (i : Nat)
  | val (n : Nat)
  | succ (a : Expr)
  | add (a b : Expr)
  | mul (a b : Expr)
  deriving DecidableEq

namespace Expr

def inc : Expr → Expr
  | .val n => .val (n+1)
  | a => .succ a

def plus : Expr → Expr → Expr
  | .val n, .val m => .val (n+m)
  | a,b => .add a b

def times : Expr → Expr → Expr
  | .val n, .val m => .val (n*m)
  | a,b => .mul a b

def shift : Expr → Expr
  | .bound i => .bound (i+1)
  | .val n => .val n
  | .succ a => .succ a.shift
  | .add a b => .add a.shift b.shift
  | .mul a b => .mul a.shift b.shift

def protect (ν : Nat → Expr) := push (.bound 0) (shift ∘ ν)

def read (ν : Nat → Expr) : Num → Expr
  | .var i => ν i
  | .zero => .val 0
  | .succ a => inc (read ν a)
  | .add a b => plus (read ν a) (read ν b)
  | .mul a b => times (read ν a) (read ν b)

theorem read_sub (ν : Nat → Expr) (σ : Nat → Num) (t : Num) :
    read ν (subTerm σ t) = read (read ν ∘ σ) t := by
  induction t <;> simp only [subTerm, read, Function.comp_apply, *]

theorem shift_inc (a : Expr) : shift (inc a) = inc a.shift := by cases a <;> rfl
theorem shift_plus (a b : Expr) : shift (plus a b) = plus a.shift b.shift := by
  cases a <;> cases b <;> rfl
theorem shift_times (a b : Expr) : shift (times a b) = times a.shift b.shift := by
  cases a <;> cases b <;> rfl

theorem read_next (ν : Nat → Expr) (t : Num) :
    read (protect ν) (subTerm nextVar t) = shift (read ν t) := by
  induction t with
  | var | zero => rfl
  | _ => simp only [subTerm, read, shift_inc, shift_plus, shift_times, *]

theorem protect_sub (ν : Nat → Expr) (σ : Nat → Num) :
    read (protect ν) ∘ under σ = protect (read ν ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact read_next ν (σ i)

def values (ns : List Nat) (i : Nat) : Expr := .val (ns.getD i 0)

theorem read_values (ns : List Nat) (t : Num) :
    read (values ns) t = .val (t.eval ns) := by
  induction t <;> simp only [read, Signed.Term.eval, *] <;> rfl

/-- Open one index in a closed body. All remaining indices are local to
inner binders. Re-evaluate operations along the path out of the binder. -/
def fill (d n : Nat) : Expr → Expr
  | .bound i => if i = d then .val n else .bound i
  | .val x => .val x
  | .succ a => inc (fill d n a)
  | .add a b => plus (fill d n a) (fill d n b)
  | .mul a b => times (fill d n a) (fill d n b)

theorem fill_inc (d n : Nat) (a : Expr) :
    fill d n (inc a) = inc (fill d n a) := by cases a <;> rfl
theorem fill_plus (d n : Nat) (a b : Expr) :
    fill d n (plus a b) = plus (fill d n a) (fill d n b) := by cases a <;> cases b <;> rfl
theorem fill_times (d n : Nat) (a b : Expr) :
    fill d n (times a b) = times (fill d n a) (fill d n b) := by cases a <;> cases b <;> rfl

theorem fill_read (d n : Nat) (ν : Nat → Expr) (t : Num) :
    fill d n (read ν t) = read (fill d n ∘ ν) t := by
  induction t with
  | var | zero => rfl
  | _ => simp only [read, fill_inc, fill_plus, fill_times, *]

theorem fill_shift (d n : Nat) (a : Expr) :
    fill (d+1) n a.shift = (fill d n a).shift := by
  induction a with
  | bound i => by_cases h : i = d <;> simp [fill, shift, h]
  | val => rfl
  | _ => simp only [shift, fill, shift_inc, shift_plus, shift_times, *]

theorem fill_protect (d n : Nat) (ν : Nat → Expr) :
    fill (d+1) n ∘ protect ν = protect (fill d n ∘ ν) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact fill_shift d n (ν i)

end Expr
end TimeTravelZF.Aux.Replay
