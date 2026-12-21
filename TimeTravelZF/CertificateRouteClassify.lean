import TimeTravelZF.CertificateRouteRange

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}


namespace Enumeration
open Plan Translation
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)

open TreeScan.Travel (cat drop catCons)
open TreeScan.Travel.Placement (joinLaw joinRules dropWidth)
variable {d i j l r : Term n}

open TreeScan (replaceBound diffLive incBound)
open TreeScan.Travel.Anchor (sizeLaw sizeRules)

open Bounds (inForm)
open Script.Scan (needLive nonzeroTerm)
open ArityProgram (formulaArity)
variable {C : Formula n}


/-- Split validated codes while retaining an equation for the original code.
The conclusion may still refer to the entire input and the traversal state. -/
def caseTag (x tag y : Term n) (j : Nat) (C : Formula n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (.eq x (cons (Nat.repeat (Term.unary .succ) j tag) y)) →
    Proof Γ C

def dispatch (k : Nat) (tag : Term n)
    (yes : ∀ {Γ : List (Formula n)}, Proof Γ (.eq x (cons (.numeral k) y)) → Proof Γ C)
    (no : caseTag x (.unary .pred tag) y (k+1) C) : caseTag x tag y k C := by
  intro Γ h
  refine casesOf (zeroCases tag) ?_ ?_
  · have e : Proof (.eq tag .zero :: Γ) (.eq tag .zero) := .logical (.premise .zero)
    have v := Descent.bump k e
    rw [Descent.bumpZero] at v
    exact yes ((PRA.under _ h).eqTrans (mapTwo .nodeCode v (.refl _)))
  · let E := Formula.eq tag (.unary .succ (.unary .pred tag))
    have e : Proof (E :: Γ) E := .logical (.premise .zero)
    have v := Descent.bump k e
    rw [Descent.bumpNext] at v
    exact no ((PRA.under _ h).eqTrans (mapTwo .nodeCode v (.refl _)))

def classify (x w : Term n) (C : Formula n)
    (atomCase : ∀ {Γ : List (Formula n)} (a : Term n),
      Proof Γ (.eq x (cons .zero a)) → Proof Γ (inForm w x) → Proof Γ C)
    (negCase : ∀ {Γ : List (Formula n)} (a : Term n),
      Proof Γ (.eq x (cons .one a)) → Proof Γ (inForm w x) → Proof Γ C)
    (pairCase : ∀ {Γ : List (Formula n)} (a b : Term n),
      Proof Γ (.eq x (split (.numeral 2) a b)) → Proof Γ (inForm w x) → Proof Γ C)
    (bindCase : ∀ {Γ : List (Formula n)} (a : Term n),
      Proof Γ (.eq x (cons (.numeral 3) a)) → Proof Γ (inForm w x) → Proof Γ C)
    (ok : Proof Δ (inForm w x)) : Proof Δ C := by
  have nz : Proof Δ (nonzeroTerm x) := .impIntro (.impElim (PRA.under _ (needLive ok))
    ((mapOne formulaArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.formRows)))
  have core : caseTag x (head x) (rest x) 0 (.imp (inForm w x) C) := by
    refine dispatch 0 _ (fun h => .impIntro (atomCase _ (PRA.under _ h) (.logical (.premise .zero)))) ?_
    refine dispatch 1 _ (fun h => .impIntro (negCase _ (PRA.under _ h) (.logical (.premise .zero)))) ?_
    refine dispatch 2 _ ?_ ?_
    · intro Γ h
      have eq := h.eqTrans (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq)
      exact .impIntro (pairCase _ _ (PRA.under _ eq) (.logical (.premise .zero)))
    refine dispatch 3 _ (fun h => .impIntro (bindCase _ (PRA.under _ h) (.logical (.premise .zero)))) ?_
    intro Γ h
    have bad := (mapOne formulaArity h).eqTrans (Bounds.overflow Bounds.formRows _ _)
    exact .impIntro (.absurd (.impElim (needLive (show Proof (inForm w x :: Γ) (inForm w x)
      from .logical (.premise .zero))) (PRA.under _ bad)))
  exact (core (Plan.unpack nz).symmEq).impElim ok

def localPair (ok : Proof Δ (inForm w x)) :
    Proof Δ (.eq (catalogue x) (bothSigns x (drop (.numeral 2) (catalogue x)))) := by
  let C := Formula.eq (catalogue x) (bothSigns x (drop (.numeral 2) (catalogue x)))
  have read : ∀ {Γ : List (Formula n)} {a b : Term n}, Proof Γ (.eq x a) →
      Proof Γ (.eq (catalogue a) (bothSigns a b)) → Proof Γ C := by
    intro Γ a b h v
    have q := (mapOne entries h).eqTrans v
    have z := (mapTwo Lists.drop (.refl (.numeral 2)) q).eqTrans
      ((dropCons _ _ _).eqTrans ((dropCons _ _ _).eqTrans (dropZero _)))
    have p := mapTwo .nodeCode (.refl (.one : Term n)) h.symmEq
    have m := mapTwo .nodeCode (.refl (.zero : Term n)) h.symmEq
    exact q.eqTrans (mapTwo .nodeCode p (mapTwo .nodeCode m z.symmEq))
  exact classify x w C (fun a h _ => read h (atom a)) (fun a h _ => read h (negative a))
    (fun a b h _ => read h (binary a b)) (fun a h _ => read h (binder a)) ok

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode