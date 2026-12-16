import TimeTravelZF.RaiseTemplates

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Raise
open Script.Scan Rename Program.Schema

variable {s : Program 2} {m : Nat} {x y a b d : Term n}

/-- The two remaining schema goals request only proof addresses. The
scope of each template is already a consequence of the matrix check. -/
structure Proofs (q : Program 3) where
  separation : ∀ {n : Nat} {Γ : List (Formula n)} (k a : Term n),
    Proof Γ (fitsAt (Ax.limit 7 k) a) →
    Proof Γ (Single.rawAt q (.binary Source.Family.separationBase a k)
      (Close.goalCtx (.unary Close.sep a)))
  replacement : ∀ {n : Nat} {Γ : List (Formula n)} (k a : Term n),
    Proof Γ (fitsAt (Ax.limit 8 k) a) →
    Proof Γ (Single.rawAt q (.binary Source.replacementBase a k)
      (Close.goalCtx (.unary Close.rep a)))

def bases {q : Program 3} (proofs : Proofs q) : Close.Bases q where
  separation k a h := .conjIntro (separation h) (proofs.separation k a h)
  replacement k a h := .conjIntro (replacement h) (proofs.replacement k a h)

def assemble {extra : Program 3} (proofs : Proofs (Close.checker extra))
    (substitution : Constructor 2 (.zero 3) (normalized (Close.checker extra))) :
    rows (Close.checker extra) :=
  Close.rowsFromBases (bases proofs) substitution

end TreeScan.Raise
end TimeTravelZF.Aux.Replay.Numeric.Internal
