import TimeTravelZF.BookProjection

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
def raise : E n → E n
  | .lit a => .lit a
  | .bound i => .bound (i+1)
  | .next t => .next (raise t)
  | .bin m t u => .bin m (raise t) (raise u)

theorem raiseInc (t : E n) : raise (inc t) = inc (raise t) := by cases t <;> rfl
theorem raiseCombine (m : Bool) (t u : E n) :
    raise (combine m t u) = combine m (raise t) (raise u) := by cases t <;> cases u <;> rfl

theorem readNext (d : Nat) (ns : Term n) (t : Num) :
    read (atDepth (d+1) ns) (subTerm nextVar t) = raise (read (atDepth d ns) t) := by
  induction t with
  | var i =>
    by_cases h : i < d
    · simp [read,subTerm,nextVar,atDepth,h,raise]
    · simp [read,subTerm,nextVar,atDepth,h,raise]
  | zero => rfl
  | _ => simp only [read,subTerm,raiseInc,raiseCombine, *]

theorem readSub (ν : Nat → E n) (σ : Nat → Num) (t : Num) :
    read ν (subTerm σ t) = read (read ν ∘ σ) t := by
  induction t <;> simp only [read,subTerm,Function.comp_apply, *]

/-- Free slots on both sides are literals. Local variables keep the
same index. This stronger relation is stable when another binder opens. -/
inductive Slot (Δ : List (Formula n)) : E n → E n → Type where
  | literal {v z : Term n} : Proof Δ (.eq v z) → Slot Δ (.lit v) (.lit z)
  | localVar (i : Nat) : Slot Δ (.bound i) (.bound i)

def Slot.more {t u : E n} (h : Slot Δ t u) : Slot Δ (raise t) (raise u) := by
  cases h with
  | literal e => exact .literal e
  | localVar i => exact .localVar (i+1)

def Slot.eq {t u : E n} (h : Slot Δ t u) : Proof Δ (.eq (encode t) (encode u)) := by
  cases h with
  | literal e => exact mapTwo .nodeCode (.refl _) e
  | localVar _ => exact .refl _

def Matches (Δ : List (Formula n)) (d : Nat) (ns ms : Term n) (σ : Nat → Num) :=
  ∀ i, Slot Δ (read (atDepth d ns) (σ i)) (atDepth d ms i)

def Matches.more {d : Nat} {σ : Nat → Num} (h : Matches Δ d a b σ) :
    Matches Δ (d+1) a b (Aux.under σ) := by
  intro i
  cases i with
  | zero =>
    change Slot Δ (atDepth (d+1) a 0) (atDepth (d+1) b 0)
    simp only [atDepth,Nat.zero_lt_succ,ite_true]
    exact .localVar 0
  | succ i =>
    change Slot Δ (read (atDepth (d+1) a) (subTerm nextVar (σ i))) (atDepth (d+1) b (i+1))
    have right : atDepth (d+1) b (i+1) = raise (atDepth d b i) := readNext d b (.var i)
    rw [readNext,right]
    exact (h i).more

def Matches.term {d : Nat} {σ : Nat → Num} (h : Matches Δ d (Env.nums w) (Env.nums g) σ)
    (t : Num) : Proof Δ (.eq (project d w (val (num (subTerm σ t))))
      (project d g (val (num t)))) := by
  refine (closeEq d _ _).eqTrans ?_
  rw [readSub]
  exact (readCongr t (ν := read (atDepth d (Env.nums w)) ∘ σ)
    (μ := atDepth d (Env.nums g)) (fun i => (h i).eq)).eqTrans (closeEq d _ _).symmEq
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
