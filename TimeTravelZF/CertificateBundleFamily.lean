import TimeTravelZF.CertificateReplyGrowth

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

open Walk (Action)
open Maximal (existsCode)
open Alignment (EqualAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up freshOk)
open Recover (fresh)
variable {r : Action n} {c : Nat} {t a : Term n} {L : HistoryInduction.Language}

/-- The depth parameter accounts for binders inside the formula. -/
def Acts (Δ : List (Formula n)) (r : Action n) (c : Nat) (σ τ : Slots n m) :=
  ∀ d i, Proof Δ (.eq (r.term (.numeral (c+d)) (σ d i)) (τ d i))

def Acts.push (h : Acts Δ r c σ τ) : Acts Δ r (c+1) (extend σ) (extend τ) := by
  have e : Standard.Fits Δ r c σ τ Term.var := h
  have p := e.push
  intro d i
  cases i using Fin.cases with
  | zero => exact p d 0
  | succ j => exact p d j.succ

def Acts.onForm (h : Acts Δ r c σ τ) (A : Formula m) :
    Proof Δ (.eq (r.form (.numeral c) (Pattern.form σ A)) (Pattern.form τ A)) := by
  have e : Standard.Fits Δ r c σ τ Term.var := h
  have p := e.formula A
  rw [Formula.subst_var,Standard.pattern,Standard.pattern] at p
  exact p

def Acts.onMarked (h : Acts Δ r c σ τ) (S : Slot n) (A : Formula m) :
    Proof Δ (.eq (r.form (.numeral c) (S.form σ A)) (S.form τ A)) := by
  have e : Slot.Fits S Δ r c σ τ Term.var := h
  have p := e.formula A
  rw [Formula.subst_var] at p
  exact p

structure Family (Δ : List (Formula n)) (m : Nat) where
  code : Slots n m → Term n
  valid : ∀ {w σ}, Admissible Δ σ w → Proof Δ (well w (code σ))
  move : ∀ {r c σ τ}, Acts Δ r c σ τ → Proof Δ (.eq (Action.form r (.numeral c) (code σ)) (code τ))
  align : ∀ {σ τ}, Stable Δ σ → Stable Δ τ → EqualAt Δ σ τ → Proof Δ (.eq (code σ) (code τ))

namespace Family

def plain (A : Formula m) : Family Δ m where
  code σ := Pattern.form σ A
  valid v := Pattern.formProof v.valid A
  move h := h.onForm A
  align l r h := Alignment.form l r h A

def marked {S : Slot n} (ok : S.Good Δ) (A : Formula m) : Family Δ m where
  code σ := S.form σ A
  valid v := (S.scope ok).syntaxOk v A
  move h := h.onMarked S A
  align l r h := Alignment.markedForm S l r h A

def pair (A B : Family Δ m) : Family Δ m where
  code σ := Assembly.conj (A.code σ) (B.code σ)
  valid v := andOk (A.valid v) (B.valid v)
  move {r c σ τ} h := (r.connective 1 (by decide) (by decide) _ _ _).eqTrans
    (pairMove 2 (A.move h) (B.move h))
  align l r h := pairMove 2 (A.align l r h) (B.align l r h)

def imply (A B : Family Δ m) : Family Δ m where
  code σ := arrow (A.code σ) (B.code σ)
  valid v := arrowOk (A.valid v) (B.valid v)
  move {r c σ τ} h := (r.connective 2 (by decide) (by decide) _ _ _).eqTrans
    (pairMove 3 (A.move h) (B.move h))
  align l r h := pairMove 3 (A.align l r h) (B.align l r h)

def every (A : Family Δ (m+1)) : Family Δ m where
  code σ := bind (A.code (extend σ))
  valid v := allOk (A.valid v.up)
  move {r c σ τ} h := (r.binder 3 (by decide) _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (A.move h.push))
  align l r h := mapTwo .nodeCode (.refl _) (A.align l.push r.push (Alignment.beneath l r h))

end Family

end TimeTravelZF.Arithmetic.Certificate.Template.Bundle
