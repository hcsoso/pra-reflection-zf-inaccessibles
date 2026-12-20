import TimeTravelZF.CertificateParameterLimit

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m j k : Nat} {Δ : List (Formula n)} {w x y : Term n}
open Pattern (Slots extend)
open Template
open Walk
open Template.Standard (Stable Admissible renForm increment skip composeSkip)
namespace Slot
variable (slot : Slot n) {σ : Slots n m} {τ : Slots n k} {r : Action n} {c : Nat}

def plug (σ : Slots n m) (f : Fin k → Term m) : Slots n k :=
  fun d i => slot.expr (σ d) (f i)

def plugOk (h : slot.Good Δ) (v : Admissible Δ σ w) (f : Fin k → Term m) :
    Admissible Δ (slot.plug σ f) w where
  valid d i := slot.exprOk h _ (v.valid d) (f i)
  stable := by
    constructor
    · intro d j le i
      exact slot.copyExpr .shift _ _ _ (v.stable.shift d j le) (f i)
    · intro d j le i t
      exact slot.copyExpr (.inst t) _ _ _ (fun l => v.stable.subst d j le l t) (f i)

theorem plugTerm (σ : Slots n m) (f : Fin k → Term m) (t : Term k) :
    slot.expr (slot.plug σ f 0) t = slot.expr (σ 0) (t.subst f) := by
  induction t with
  | var => rfl
  | app p xs ih => simp only [Term.subst,expr,ih]

theorem plugUp (σ : Slots n m) (f : Fin k → Term m) :
    extend (slot.plug σ f) = slot.plug (extend σ)
      (Fin.cases (.var 0) (fun i => (f i).rename Fin.succ)) := by
  funext d i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (slot.underExpr σ d (f i)).symm

theorem plugForm (σ : Slots n m) (f : Fin k → Term m) (A : Formula k) :
    slot.form (slot.plug σ f) A = slot.form σ (A.subst f) := by
  induction A generalizing m with
  | falsum => rfl
  | eq x y =>
    have e := congr (congrArg equals (slot.plugTerm σ f x)) (slot.plugTerm σ f y)
    exact e
  | imp a b l r =>
    have e := congr (congrArg arrow (l σ f)) (r σ f)
    exact e
  | conj a b l r =>
    have e := congr (congrArg Assembly.conj (l σ f)) (r σ f)
    exact e
  | all a ih =>
    change bind (slot.form (extend (slot.plug σ f)) a) = _
    rw [slot.plugUp]
    exact congrArg bind (ih _ _)
  | ex a ih =>
    change Maximal.existsCode (slot.form (extend (slot.plug σ f)) a) = _
    rw [slot.plugUp]
    exact congrArg Maximal.existsCode (ih _ _)

/-- Only the conclusion of this closed proof must avoid the marker.
Intermediate equations may have arbitrary arities. -/
def specialize (h : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (f : Fin k → Term m) {A : Formula k} (p : Proof [] A) (b : formulaPeak A < slot.arity) :
    Row Δ w (G.tail 0) (slot.form σ (A.subst f)) := by
  rw [← slot.plugForm]
  exact (Standard.applyFixed (slot.plugOk h v f) G p).cast (slot.staticForm _ A b)

end Slot
end TimeTravelZF.Arithmetic.Certificate.Parameter
