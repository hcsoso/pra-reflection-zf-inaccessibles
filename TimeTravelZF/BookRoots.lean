import TimeTravelZF.BookLive

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
def rootChecked (j : Nat) (lt : j < 13) (e : Stock.Entry) (same : book j = e)
    (ok : Proof Δ (.eq (ctx (.binary (Source.Quote.addr e.tree e.ctx) .zero .zero)) g)) :
    Proof Δ (provesAt rule (lowered (.binary (Source.Quote.addr e.tree e.ctx) .zero .zero)) g) := by
  subst e
  exact quoted (j,[]) ((listed j []).mpr ⟨lt,rootPath _⟩) (.refl _) (lowerLive _)
    ((lowerContext _).eqTrans ok)

def closedRoot {A : F} (d : Source.Closed A) (j : Nat) (lt : j < 13)
    (same : book j = closed d) :
    Proof Δ (provesAt rule (lowered (ClosedUse.raw d)) (push (ClosedUse.form A) .zero)) :=
  rootChecked j lt (closed d) same (ClosedUse.rawCtx d)

def savedRoot (w : Replace.Saved) (j : Nat) (lt : j < 13) (same : book j = saved w) :
    Proof Δ (provesAt rule (lowered (.binary w.address .zero .zero))
      (.binary w.context .zero .zero)) :=
  rootChecked j lt (saved w) same (Stock.addressContext _ _ _ _)

theorem descendAppend (p : List Bool) (b : Bool) (t : Term n) :
    descend (p ++ [b]) t = (if b then rhs (descend p t) else lhs (descend p t)) := by
  induction p generalizing t with
  | nil => rfl
  | cons a p ih => exact ih (if a then rhs t else lhs t)

def child (j : Nat) (p : List Bool) (side : Bool) (lt : j < 13)
    (edge : p ++ [side] ∈ paths (interior j))
    (eq : Proof Δ (.eq x (if side then rhs (address (j,p)) else lhs (address (j,p)))))
    (live : Proof Δ (nonzeroTerm x)) (same : Proof Δ (.eq (ctx x) g)) :
    Proof Δ (provesAt rule x g) := by
  refine quoted (j,p ++ [side]) ((listed _ _).mpr ⟨lt,edge⟩) ?_ live same
  change Proof Δ (.eq x (descend (p ++ [side]) (root j)))
  rw [descendAppend]
  exact eq
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
