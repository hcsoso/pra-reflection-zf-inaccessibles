import TimeTravelZF.SetAxioms

set_option autoImplicit false
namespace TimeTravelZF.ZF.Boundary
open Formula

/-- Transitivity of the set in slot u. -/
def transitiveAt (u : Nat) : Formula :=
  all (all ((mem 0 1).imp ((mem 1 (u+2)).imp (mem 0 (u+2)))))

def pairAt (a x y : Nat) : Formula :=
  all ((mem 0 (a+1)).iff ((eq 0 (x+1)).disj (eq 0 (y+1))))

/-- Kuratowski pairs in an arbitrary ambient relation. The nested slots
are the unordered pair, singleton and graph entry, in that order. -/
def relates (f x y : Nat) : Formula :=
  ex (.conj (mem 0 (f+1)) (ex (ex (.conj (pairAt 1 (x+3) (x+3))
    (.conj (pairAt 0 (x+3) (y+3)) (pairAt 2 1 0))))))

def inductiveSet : Formula :=
  .conj (ex (.conj (mem 0 1) (all (.neg (mem 0 1)))))
    (all ((mem 0 1).imp (ex (.conj (mem 0 2)
      (all ((mem 0 1).iff ((mem 0 2).disj (eq 0 2))))))))

/-- The subset variable ranges over the ambient universe. -/
def fullPower : Formula :=
  all ((mem 0 1).imp (ex (.conj (mem 0 2)
    (all ((mem 0 1).iff (all ((mem 0 1).imp (mem 0 3))))))))

/-- Under the last universal quantifier the slots are x, Q, f, a, U.
The graph f need not be a member of U or be functional. -/
def collect : Formula :=
  all ((mem 0 1).imp (all (ex (.conj (mem 0 3) (.conj (transitiveAt 0)
    (all ((mem 0 3).imp ((ex (.conj (mem 0 5) (relates 3 1 0))).imp
      (ex (.conj (mem 0 2) (relates 3 1 0)))))))))))

def closed : Formula :=
  .conj (transitiveAt 0) (.conj (ex (.conj (mem 0 1) inductiveSet)) (.conj fullPower collect))

/-- A top universe with n further universes below it. -/
def tower : Nat → Formula
  | 0 => closed
  | n+1 => .conj closed (.ex (.conj (.mem 0 1) (tower n)))

def assumptions : Nat → List Formula
  | 0 => []
  | n+1 => [.ex (tower n)]

theorem scoped_tower (n : Nat) : Scoped 1 (tower n) := by
  have root : Scoped 1 closed := by decide
  induction n with
  | zero => exact root
  | succ n ih =>
    exact (scoped_conj _ _ _).mpr ⟨root,(scoped_ex _ _).mpr
      ((scoped_conj _ _ _).mpr ⟨by decide,scoped_mono ih (by decide)⟩)⟩

theorem scoped_assumptions (n : Nat) : ∀ A ∈ assumptions n, Scoped 0 A := by
  cases n with
  | zero => simp [assumptions]
  | succ n => simpa only [assumptions,List.forall_mem_singleton,scoped_ex] using scoped_tower n

universe u
variable {α : Type u} (R : α → α → Prop)

def TransitiveSet (U : α) := ∀ y x, R x y → R y U → R x U
def PairSet (a x y : α) := ∀ z, R z a ↔ z = x ∨ z = y
def GraphAt (f x y : α) := ∃ e, R e f ∧ ∃ s b, PairSet R s x x ∧ PairSet R b x y ∧ PairSet R e s b
def InductiveSet (I : α) := (∃ z, R z I ∧ ∀ x, ¬ R x z) ∧
  ∀ x, R x I → ∃ y, R y I ∧ ∀ z, R z y ↔ R z x ∨ z = x
def FullPower (U : α) := ∀ a, R a U → ∃ b, R b U ∧ ∀ X, R X b ↔ ∀ z, R z X → R z a
def Collects (U : α) := ∀ a, R a U → ∀ f, ∃ Q, R Q U ∧ TransitiveSet R Q ∧
  ∀ x, R x a → (∃ y, R y U ∧ GraphAt R f x y) → ∃ y, R y Q ∧ GraphAt R f x y
def Closed (U : α) := TransitiveSet R U ∧ (∃ I, R I U ∧ InductiveSet R I) ∧
  FullPower R U ∧ Collects R U

def Tower : Nat → α → Prop
  | 0, U => Closed R U
  | n+1, U => Closed R U ∧ ∃ V, R V U ∧ Tower n V

theorem holds_closed (ρ : Nat → α) : Holds R ρ closed ↔ Closed R (ρ 0) := by
  simp only [closed,transitiveAt,inductiveSet,fullPower,collect,relates,pairAt,
    Closed,TransitiveSet,InductiveSet,FullPower,Collects,GraphAt,PairSet,
    holds_all,holds_imp,holds_iff,holds_disj,Holds,push_zero,push_succ]

theorem holds_tower (n : Nat) (ρ : Nat → α) : Holds R ρ (tower n) ↔ Tower R n (ρ 0) := by
  induction n generalizing ρ with
  | zero => exact holds_closed R ρ
  | succ n ih => simp only [tower,Tower,Holds,holds_closed,ih,push_zero,push_succ]

theorem holds_positive (n : Nat) (ρ : Nat → α) :
    (∀ A ∈ assumptions (n+1), Holds R ρ A) ↔ ∃ U, Tower R n U := by
  simp only [assumptions,List.forall_mem_singleton,Holds,holds_tower,push_zero]

end TimeTravelZF.ZF.Boundary
