import TimeTravelZF.CertificateGuard

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP
open Aux.Replay.Numeric.Internal (gate)
variable {n : Nat} {Γ : List (Formula n)} {B : Formula n} {s f : P} {j d : Nat}

def ρ (s : P) (Γ : List (Formula n)) (B : Formula n) (j d : Nat) :=
  env s (annotated Γ B j d)
def Pass (f s : P) (Γ : List (Formula n)) (B : Formula n) (j d : Nat) :=
  f.eval (ρ s Γ B j d) = 1
def Safe (j : Nat) (f : P) := ∀ {m : Nat} (Δ : List (Formula m)) (A : Formula m)
  (s : P) (d : Nat), Before s (annotated Δ A j d) → Pass f s Δ A j d →
    Derives (annotated Δ A j d) Δ A

def fetch (p : P) := readTable.apply₃ current (.proj 1) p
def single := fetch data
def left := fetch (lhs data)
def right := fetch (rhs data)
def line (w g a : P) := stack w (stack g a)
def here (a : P) := line width ctx a
def consequent (r : P) := rhs (rhs r)
def first (r : P) := lhs (rhs r)
def second (r : P) := rhs (rhs r)
def binary (i : Nat) (x y : P) := tagNode i (stack x y)
def both (u v : P) := gate u yes v

theorem headEval : header.eval (ρ s Γ B j d) = sequent Γ B := by
  rw [header,lhsValue,current,project,ρ,env,first₂,annotated,fstNode]
theorem widthEval : width.eval (ρ s Γ B j d) = n := by
  rw [width,lhsValue,headEval,sequent,fstNode]
theorem ctxEval : ctx.eval (ρ s Γ B j d) = context Γ := by
  rw [ctx,lhsValue,rhsValue,headEval,sequent,sndNode,fstNode]
theorem goalEval : goal.eval (ρ s Γ B j d) = formula B := by
  rw [goal,rhsValue,rhsValue,headEval,sequent,sndNode,sndNode]
theorem dataEval : data.eval (ρ s Γ B j d) = d := by
  rw [data,rhsValue,rhsValue,current,project,ρ,env,first₂,annotated,sndNode,sndNode]
theorem tagEval : tag.eval (ρ s Γ B j d) = j := by
  rw [tag,lhsValue,rhsValue,current,project,ρ,env,first₂,annotated,sndNode,fstNode]

theorem fetchEval {p : Nat} (h : f.eval (ρ s Γ B j d) = p) (lt : p < annotated Γ B j d) :
    (fetch f).eval (ρ s Γ B j d) = out s p := by
  rw [fetch,app₃,h,current,project,project,ρ,env,first₂,last₂]
  exact eval_readTable s lt

theorem lessData : d < annotated Γ B j d :=
  Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _)
theorem lessLeft : fstN d < annotated Γ B j d :=
  Nat.lt_of_le_of_lt (Nat.le_trans (unpair_fst_le _) (Nat.sub_le _ _)) lessData
theorem lessRight : sndN d < annotated Γ B j d :=
  Nat.lt_of_le_of_lt (Nat.le_trans (unpair_snd_le _) (Nat.sub_le _ _)) lessData

theorem singleEval : single.eval (ρ s Γ B j d) = out s d := fetchEval dataEval lessData
theorem leftEval : left.eval (ρ s Γ B j d) = out s (fstN d) :=
  fetchEval (by rw [lhsValue,dataEval]) lessLeft
theorem rightEval : right.eval (ρ s Γ B j d) = out s (sndN d) :=
  fetchEval (by rw [rhsValue,dataEval]) lessRight

theorem comparison (u v : P) : Pass (expect u v) s Γ B j d ↔
    u.eval (ρ s Γ B j d) = v.eval (ρ s Γ B j d) := by
  rw [Pass,expect,Scan.gateValue,yes,eval_constNat]
  split <;> simp_all

theorem bothPass (u v : P) : Pass (both u v) s Γ B j d ↔
    Pass u s Γ B j d ∧ Pass v s Γ B j d := by
  unfold Pass both
  rw [Scan.gateValue,yes,eval_constNat]
  split <;> simp_all

theorem stackValue (u v : P) (r : Fin 2 → Nat) :
    (stack u v).eval r = node (u.eval r) (v.eval r) := eval_nodeCode _ _
theorem tagValue (i : Nat) (u : P) (r : Fin 2 → Nat) :
    (tagNode i u).eval r = node i (u.eval r) := by rw [tagNode,stackValue,eval_constNat]
theorem lineValue (w g a : P) (r : Fin 2 → Nat) :
    (line w g a).eval r = conclusion (w.eval r) (g.eval r) (a.eval r) := by
  rw [line,stackValue,stackValue]; rfl
theorem hereValue (a : P) :
    (here a).eval (ρ s Γ B j d) = conclusion n (context Γ) (a.eval (ρ s Γ B j d)) := by
  rw [here,lineValue,widthEval,ctxEval]

def dispatch : Nat → (Nat → P) → P
  | 0, _ => .zero 2
  | k+1, tests => ifZero.apply₃ (expect tag (constNat 2 k)) (dispatch k tests) (tests k)

theorem dispatchValue (k : Nat) (tests : Nat → P) :
    Pass (dispatch k tests) s Γ B j d ↔ j < k ∧ Pass (tests j) s Γ B j d := by
  induction k with
  | zero => exact iff_of_false Nat.zero_ne_one (fun h => Nat.not_lt_zero _ h.1)
  | succ k ih =>
    rw [Pass,dispatch,app₃,eval_ifZero,expect,Scan.gateValue,tagEval,eval_constNat,yes,eval_constNat]
    by_cases e : j = k
    · subst j
      simp [Pass]
    · simp only [e,↓reduceIte]
      exact ih.trans (and_congr_left' (by omega))

def algorithm (tests : Nat → P) := guard (dispatch 18 tests)
theorem localSound {tests : Nat → P} (h : ∀ i, i < 18 → Safe i (tests i)) :
    sound (algorithm tests) := by
  apply soundOfLocal
  intro n Γ B j d p ih hit
  obtain ⟨lt,e⟩ := (dispatchValue (Γ := Γ) (B := B) (s := algorithm tests)
    (j := j) (d := d) 18 tests).mp hit
  exact h j lt Γ B _ d ih e

theorem assemble {tests : Nat → P} (lt : j < 18)
    (h : Pass (tests j) (algorithm tests) Γ B j d) :
    out (algorithm tests) (annotated Γ B j d) = sequent Γ B :=
  emit ((dispatchValue 18 tests).mpr ⟨lt,h⟩)

end TimeTravelZF.Arithmetic.Certificate.Base