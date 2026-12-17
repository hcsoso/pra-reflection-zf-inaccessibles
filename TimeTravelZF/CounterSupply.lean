import TimeTravelZF.CounterLeaves
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Template
open Rename
variable {m : Nat} {ρ u v : Rename.Slots n} {g b q r k : Term n}

variable {Γ : List Pattern} {A B : Pattern}

theorem compatible (A : Pattern) (fit : A.width ≤ m) (h : ∀ j, j < m → u j = v j) :
    Pattern.code ρ u A = Pattern.code ρ v A := by
  induction A generalizing u v m with
  | eq x y | mem x y =>
    simp only [Pattern.width] at fit
    rw [Pattern.code,Pattern.code,h x (by omega),h y (by omega)]
  | value i x => rw [Pattern.code,Pattern.code,h x fit]
  | neg A ih => rw [Pattern.code,Pattern.code,ih fit h]
  | conj A B ih jh =>
    have e := Nat.max_le.mp fit
    rw [Pattern.code,Pattern.code,ih e.1 h,jh e.2 h]
  | ex A ih =>
    simp only [Pattern.width] at fit
    rw [Pattern.code,Pattern.code]
    refine congrArg existsCode (ih (m := m+1) (by omega) ?_)
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg (Term.unary .succ) (h i (by omega))

theorem closedAxiom (I : ZF.AxiomInstance) (ok : I.WellScoped) :
    Pattern.code ρ v (.ofZF I.formula) = shapeTerm 0 Term.numeral I.formula := by
  have sc : (Pattern.ofZF I.formula).width ≤ 0 := by
    rw [Pattern.ofZF_width]
    exact ZF.AxiomInstance.scoped_formula ok
  exact (compatible _ sc (v := Term.numeral) (fun j hj => False.elim (by omega))).trans
    (Pattern.quoted _)

inductive Supply (Δ : List (Formula n)) (ρ v : Rename.Slots n) (g : Term n) :
    List Pattern → Type where
  | nil : Supply Δ ρ v g []
  | cons {A : Pattern} {Γ : List Pattern} : Proof Δ (present g (Pattern.code ρ v A)) → Supply Δ ρ v g Γ →
      Supply Δ ρ v g (A :: Γ)

namespace Supply

def get : {Γ : List Pattern} → Supply Δ ρ v g Γ → A ∈ Γ → Proof Δ (present g (Pattern.code ρ v A))
  | [], .nil, h => False.elim (by simp at h)
  | B :: Γ, .cons head tail, h => by
    by_cases e : A = B
    · exact e.symm ▸ head
    · exact get tail ((List.mem_cons.mp h).resolve_left e)

def keep (x : Term n) : {Γ : List Pattern} → Supply Δ ρ v g Γ → Supply Δ ρ v (TreeScan.push x g) Γ
  | [], .nil => .nil
  | _ :: _, .cons head tail => .cons (presentTail _ head) (keep x tail)

def add (s : Supply Δ ρ v g Γ) (A : Pattern) :
    Supply Δ ρ v (TreeScan.push (Pattern.code ρ v A) g) (A :: Γ) :=
  .cons (presentHead _ _) (keep _ s)

def move : {Γ : List Pattern} → Supply Δ ρ v g Γ →
    Supply Δ ρ (extend v) (lifted g) (Γ.map Pattern.lift)
  | [], .nil => .nil
  | A :: _, .cons head tail =>
    .cons (memTransport (.refl _) (Pattern.liftedCode ρ v A).symmEq (liftPresent head)) (move tail)

end Supply

/-- The script and its exact length are fixed before choosing a
context or a suspended stack. -/
structure Recipe (ρ v : Rename.Slots n) (m : Nat) (Γ : List Pattern) where
  program : Term n
  cost : Term n
  run : ∀ {Δ : List (Formula n)} {d g : Term n} (b : Term n),
    Clauses.Covers Δ d m v → Proof Δ (inScope d g) → Supply Δ ρ v g Γ →
      Proof Δ (segment program d g b cost)

namespace Recipe

def clashAt (yes : A ∈ Γ) (no : A.neg ∈ Γ) : Recipe ρ v m Γ where
  program := TreeScan.push .zero (Pattern.code ρ v A)
  cost := .one
  run b _ sc h := clash _ b (.conjLeft (scopePass (memberScope sc (h.get yes)))) (h.get yes) (h.get no)

def reflAt (x : Nat) (no : Pattern.neg (.eq x x) ∈ Γ) : Recipe ρ v m Γ where
  program := TreeScan.push .one (v x)
  cost := .one
  run b _ _ h := reflexive _ b (h.get no)

def axAt (I : ZF.AxiomInstance) (ok : I.WellScoped) (no : (Pattern.ofZF I.formula).neg ∈ Γ) :
    Recipe ρ v m Γ where
  program := TreeScan.push (.numeral 3) (.numeral I.code)
  cost := .one
  run b _ _ h := by
    have mem := h.get no
    rw [Pattern.code,closedAxiom I ok] at mem
    exact axiomLeaf I ok _ b mem

def replace (x y : Nat) (fit : A.width ≤ m+1) (same : Pattern.eq x y ∈ Γ)
    (yes : A.plug x ∈ Γ) (no : (A.plug y).neg ∈ Γ) : Recipe ρ v m Γ where
  program := replaceCode (v x) (v y) (Pattern.code ρ (extend v) A)
  cost := .one
  run b cover _ h := replaceAt b (Pattern.scope _ _ fit cover.more) (h.get same)
    (memTransport (.refl _) (Pattern.pluggedCode ρ v A x) (h.get yes))
    (memTransport (.refl _) (mapTwo .nodeCode (.refl _) (Pattern.pluggedCode ρ v A y)) (h.get no))

end Recipe

end Template

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
