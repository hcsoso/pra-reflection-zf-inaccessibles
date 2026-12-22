import TimeTravelZF.CertificateParameterLimit

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
variable {n m : Nat} {S T : Slot n} {Δ : List (Formula n)}
set_option maxHeartbeats 600000

/-- Changing a code by a proved equality preserves a rendered formula,
    including occurrences under binders and in unary recursion bases. -/
structure Agreement (Δ : List (Formula n)) (S T : Slot n) where
  arity : S.arity = T.arity
  symbols : ∀ i, Proof Δ (.eq (S.symbols i) (T.symbols i))
  unary : ∀ i, Proof Δ (.eq (S.unarySymbols i) (T.unarySymbols i))

namespace Agreement
variable (h : Agreement Δ S T)

def gate {x y : Term n} (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (RootCode.gate x) (RootCode.gate y)) :=
  mapThree RootCode.guardP (mapTwo Symbol.valid e (.refl _)) e (.refl _)

mutual
  def heads {m : Nat} (p : Program m) : Proof Δ (.eq (S.code p) (T.code p)) := by
    match p with
    | .zero _ | .succ | .proj _ => exact .refl _
    | @Program.comp j l f gs =>
      rw [code,code]
      by_cases yes : S.marked l j
      · have same : T.marked l j := ⟨yes.1,yes.2.trans h.arity⟩
        rw [ite_eq_left yes,ite_eq_left same]
        exact h.symbols (channel f)
      · have same : ¬T.marked l j := fun eq => yes ⟨eq.1,eq.2.trans h.arity.symm⟩
        rw [ite_eq_right yes,ite_eq_right same]
        exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
          (mapTwo .nodeCode (heads f) (vectors gs)))
    | .recNat f g =>
      rw [code,code,recOutput,recOutput,h.arity]
      cases tag : recTag T.arity f with
      | some i => exact gate (h.unary i)
      | none => exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (heads f) (heads g))
  def vectors {m j : Nat} (ps : Arguments m j) : Proof Δ (.eq (S.many ps) (T.many ps)) := by
    match ps with
    | .nil => exact .refl _
    | .cons f fs => exact mapTwo .nodeCode (heads f) (vectors fs)
end

def terms (σ τ : Fin m → Term n) (eq : ∀ i, Proof Δ (.eq (σ i) (τ i))) (t : Term m) :
    Proof Δ (.eq (S.expr σ t) (T.expr τ t)) := by
  match t with
  | .var i => exact eq i
  | .app f xs =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (h.heads f)
      (argsEq (xs := fun i => S.expr σ (xs i)) (ys := fun i => T.expr τ (xs i))
        (fun i => terms σ τ eq (xs i)))))

def beneath {σ τ : Slots n m} (eq : ∀ d i, Proof Δ (.eq (σ d i) (τ d i)))
    (d : Nat) (i : Fin (m+1)) : Proof Δ (.eq (extend σ d i) (extend τ d i)) := by
  cases i using Fin.cases with
  | zero => exact .refl _
  | succ i => exact eq (d+1) i

def formulas {m : Nat} (σ τ : Slots n m) (eq : ∀ d i, Proof Δ (.eq (σ d i) (τ d i)))
    (A : Formula m) : Proof Δ (.eq (S.form σ A) (T.form τ A)) := by
  match A with
  | .falsum => exact .refl _
  | .eq x y => exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (h.terms _ _ (eq 0) x) (h.terms _ _ (eq 0) y))
  | .imp a b | .conj a b => exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (formulas σ τ eq a) (formulas σ τ eq b))
  | .all a | .ex a => exact mapTwo .nodeCode (.refl _) (formulas _ _ (beneath eq) a)

def context (σ τ : Slots n m) (eq : ∀ d i, Proof Δ (.eq (σ d i) (τ d i)))
    {g g' : Term n} (ctx : Proof Δ (.eq g g')) (xs : List (Formula m)) :
    Proof Δ (.eq (S.language.stack σ g xs) (T.language.stack τ g' xs)) := by
  match xs with
  | [] => exact ctx
  | A :: Γ => exact mapTwo .nodeCode (h.formulas σ τ eq A) (context σ τ eq ctx Γ)

end Agreement
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
