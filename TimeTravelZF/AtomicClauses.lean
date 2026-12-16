import TimeTravelZF.CheckedAssembly

/-! Closed counterexamples to symmetry and atomic congruence. The same
closed derivation is used regardless of the eventual choice of slots. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Clause
open ZF ZF.Bisimulation

abbrev image (D : Formula) := tr templates D
abbrev Refutes (n : Nat) (D : Formula) := Der n 0 [image D]

def closeOne {n : Nat} {D : Formula} (d : Refutes (n+1) D) : Refutes n D.ex :=
  Der.witness (A := image D) (List.mem_cons_self ..)
    (Der.keep (Δ := [image D]) (by intro X h; cases List.mem_singleton.mp h; exact List.mem_cons_self ..) d)

def freeze {D : Formula} (d : Refutes 0 D) : Closed (image D) := ⟨d.erase, d.checked⟩

def symmBody (i j : Nat) := Formula.conj (.eq i j) (.neg (.eq j i))
def symmetry := (symmBody 0 1).ex.ex

def symmProof : Refutes 2 (symmBody 0 1) := by
  refine Der.unpack (A := sameAt 0 1) (B := (sameAt 1 0).neg) (List.mem_cons_self ..) ?_
  exact Der.sameSymm (a := 0) (b := 1) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def symmClosed : Closed (image symmetry) := freeze (closeOne (closeOne symmProof))

inductive Rel where
  | eq | mem
  deriving DecidableEq

def Rel.atom : Rel → Nat → Nat → Formula
  | .eq => Formula.eq
  | .mem => Formula.mem

def body (r : Rel) (i j k l : Nat) :=
  Formula.conj (.eq k i) (.conj (.eq j l) (.conj (r.atom i j) (r.atom k l).neg))

def congruence (r : Rel) := (body r 0 1 2 3).ex.ex.ex.ex

private def pack {n : Nat} {A B C D : Formula}
    (d : Der n 0 [image A, image B, image C, image D]) :
    Refutes n (.conj A (.conj B (.conj C D))) := by
  let a := image A
  let b := image B
  let c := image C
  let e := image D
  refine Der.unpack (A := a) (B := .conj b (.conj c e)) (List.mem_cons_self ..) ?_
  refine Der.unpack (A := b) (B := .conj c e)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
  refine Der.unpack (A := c) (B := e)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
  refine Der.keep ?_ d
  intro X hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp [a,b,c,e]

def bodyProof (r : Rel) : Refutes 4 (body r 0 1 2 3) := by
  unfold body
  apply pack
  cases r with
  | eq =>
    exact Der.sameCongr (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide)
      (List.mem_cons_self ..) (by exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  | mem =>
    exact Der.belongsCongr (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide) (by decide) (by decide)
      (List.mem_cons_self ..) (by exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

def congrClosed (r : Rel) : Closed (image (congruence r)) :=
  freeze (closeOne (closeOne (closeOne (closeOne (bodyProof r)))))

theorem symm_scope : symmetry.Scoped 0 := by decide
theorem congr_scope (r : Rel) : (congruence r).Scoped 0 := by cases r <;> decide

/-- The final negative conjunction can be split into clashes with
these positive assumptions. A negative literal counts as one assumption. -/
inductive Supported (Γ : Ctx) : Nat → Formula → Prop where
  | last {A : Formula} : image A ∈ Γ → Supported Γ 0 A
  | more {A B : Formula} {k : Nat} :
      image A ∈ Γ → Supported Γ k B → Supported Γ (k+1) (.conj A B)

def openAt : Formula → List Nat → Formula
  | D, [] => D
  | .ex A, i :: is => openAt (A.instantiate i) is
  | D, _ :: _ => D

def binders : Nat → Formula → Prop
  | 0, _ => True
  | k+1, .ex A => binders k A
  | _+1, _ => False

theorem binders_rename (k : Nat) (A : Formula) (σ : Nat → Nat) :
    binders k (A.rename σ) ↔ binders k A := by
  induction k generalizing A σ with
  | zero => simp only [binders]
  | succ k ih => cases A <;> simp only [Formula.rename, binders, ih]

theorem open_symmetry (i j : Nat) : openAt symmetry [j,i] = symmBody i j := rfl

theorem open_congruence (r : Rel) (i j k l : Nat) :
    openAt (congruence r) [l,k,j,i] = body r i j k l := by cases r <;> rfl

end TimeTravelZF.Aux.Replay.Numeric.Source.Clause
