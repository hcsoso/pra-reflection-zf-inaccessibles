import TimeTravelZF.SourceInduction

/-! A closed proof can be used in a larger context without traversing
its interior. Check the original at depth zero, enlarge its depth and
then weaken to the actual context. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux

theorem Tree.moreDepth {t : Tree} {n m n' m' : Nat} {Γ : Ctx}
    (ok : t.check n m Γ = true) (hn : n ≤ n') (hm : m ≤ m') :
    t.check n' m' Γ = true := by
  induction t generalizing n m n' m' Γ <;>
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
  all_goals try exact ok
  case keep _ _ ih => exact ⟨ok.1, ih ok.2 hn hm⟩
  case cut _ _ _ ih jh =>
    exact ⟨⟨⟨Nat.le_trans ok.1.1.1 hn, Nat.le_trans ok.1.1.2 hm⟩, ih ok.1.2 hn hm⟩, jh ok.2 hn hm⟩
  case unpack _ _ _ ih => exact ⟨ok.1, ih ok.2 hn hm⟩
  case split _ _ _ _ ih jh => exact ⟨⟨ok.1.1, ih ok.1.2 hn hm⟩, jh ok.2 hn hm⟩
  case doubleNeg _ _ ih => exact ⟨ok.1, ih ok.2 hn hm⟩
  case witness _ _ ih => exact ⟨ok.1, ih ok.2 (Nat.succ_le_succ hn) hm⟩
  case instanceAt _ _ _ ih => exact ⟨⟨Nat.lt_of_lt_of_le ok.1.1 hn, ok.1.2⟩, ih ok.2 hn hm⟩
  case witnessN _ _ ih => exact ⟨ok.1, ih ok.2 hn (Nat.succ_le_succ hm)⟩
  case instanceN _ _ _ ih => exact ⟨⟨Nat.le_trans ok.1.1 hm,ok.1.2⟩, ih ok.2 hn hm⟩
  case insertFailures =>
    exact ⟨⟨⟨ZF.Formula.scoped_mono ok.1.1.1 (Nat.succ_le_succ hn),ok.1.1.2⟩,ok.1.2⟩,ok.2⟩
  case collection =>
    exact ⟨⟨Nat.lt_of_lt_of_le ok.1.1 hn, ZF.Formula.scoped_mono ok.1.2 (Nat.add_le_add_right hn _)⟩,ok.2⟩
  all_goals grind [F.Fits]

namespace Replay.Numeric.Source
open ZF ZF.Bisimulation Arithmetic Coding Stopping

structure Closed (A : F) where
  proof : Tree
  valid : proof.check 0 0 [A] = true

def Closed.use {A : F} (d : Closed A) := Tree.keep [A] d.proof

theorem Closed.checked {A : F} (d : Closed A) {Γ : Ctx} {n m : Nat} (h : A ∈ Γ) :
    d.use.check n m Γ = true := by
  rw [Closed.use, Tree.check, Bool.and_eq_true, selectable_iff]
  exact ⟨by simpa, Tree.moreDepth d.valid (Nat.zero_le _) (Nat.zero_le _)⟩

def axiomLeaf (I : AxiomInstance) (h : I.WellScoped) :
    Closed (tr templates I.formula).neg :=
  let d := interpreter.axiomCase (n := 0) (Γ := [(templates.translate I.formula).neg])
    I h (List.mem_cons_self ..)
  ⟨Der.erase d, Der.checked d⟩

/-- One fixed refutation of the existence of a non-reflexive object. -/
def diagonal (i : Nat) := tr templates (.eq i i)
def failure := F.ex (diagonal 0).neg

def diagonalLeaf : Closed failure :=
  let d : Der 0 0 [failure] := Der.witness (A := (diagonal 0).neg)
    (List.mem_cons_self ..) (Der.sameRefl (i := 0) (by decide) (List.mem_cons_self ..))
  ⟨d.erase,d.checked⟩

theorem diagonal_inst (i : Nat) : (diagonal 0).inst i = diagonal i := by
  rw [diagonal, ← tr_inst]
  rfl

def reflTree (i : Nat) := Tree.cut failure diagonalLeaf.use
  (.instanceAt (diagonal 0).neg i (.clash (diagonal i).neg))

theorem refl_checked {i n : Nat} {Γ : Ctx} (hi : i < n) (h : (diagonal i).neg ∈ Γ) :
    (reflTree i).check n 0 Γ = true := by
  have fits : failure.Fits n 0 :=
    F.embed_fits (templates.preservesScope (A := .ex (.neg (.eq 0 0))) (by simp)) 0
  have inst : (diagonal 0).neg.inst i = (diagonal i).neg :=
    congrArg F.neg (diagonal_inst i)
  rw [reflTree, Tree.check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨fits, diagonalLeaf.checked (List.mem_cons_self ..)⟩, ?_⟩
  simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, containsAt_iff, inst]
  exact ⟨⟨hi,List.mem_cons_self ..⟩,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h),
    List.mem_cons_self ..⟩

end Replay.Numeric.Source
end TimeTravelZF.Aux
