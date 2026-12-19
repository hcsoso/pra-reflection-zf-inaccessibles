import TimeTravelZF.BoundaryTITransferTraces
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)

variable {n m x y : Nat} {Γ : Ctx} {t : Num}

def useThree {A B C : F} (l : A ∈ Γ) (r : B ∈ Γ) (bad : C.neg ∈ Γ)
    (h : ((A.conj B).conj C.neg).neg ∈ Γ) : Der n m Γ := by
  refine split h (split (List.mem_cons_self ..) ?_ ?_) ?_
  · exact clash (tail l) (List.mem_cons_self ..)
  · exact clash (tail r) (List.mem_cons_self ..)
  · exact clash (List.mem_cons_of_mem _ bad) (List.mem_cons_self ..)

theorem renSucc (σ : Nat → Nat) (y x : Nat) :
    (Rows.successor y x).rename σ = Rows.successor (σ y) (σ x) := by
  simp only [Rows.successor, Rows.alternative, F.all, F.iff, F.imp, F.rename,
    Agreement.renameBelongs, renameSameAt]
  rfl

theorem subSucc (σ : Nat → Num) (y x : Nat) :
    (Rows.successor y x).substN σ = Rows.successor y x :=
  substEmbed σ (ZF.Bisimulation.templates.translate (ZF.Omega.successor x y))

def atPair (t : Num) (x y : Nat) (A : F) :=
  ((A.instN t).rename (ZF.up (ZF.push x id))).inst y

def openPair {A B C : F} (hi : width t ≤ m) (hx : x < n) (hy : y < n)
    (h : (failure A B C).neg ∈ Γ)
    (l : atPair t x y A ∈ Γ) (s : atPair t x y B ∈ Γ)
    (bad : (atPair t x y C).neg ∈ Γ) : Der n m Γ := by
  refine instanceN hi h ?_
  simp only [F.instN,F.substN]
  refine instanceAt hx (List.mem_cons_self ..) ?_
  simp only [F.inst,F.rename]
  refine instanceAt hy (List.mem_cons_self ..) ?_
  simp only [F.inst,F.rename]
  exact useThree (List.mem_cons_of_mem _ (tail l)) (List.mem_cons_of_mem _ (tail s))
    (List.mem_cons_of_mem _ (tail bad)) (List.mem_cons_self ..)

theorem pairRep (t i : Num) (x y a : Nat) :
    atPair t x y (represents i a) =
      represents (subTerm (ZF.push t Signed.Term.var) i)
        (ZF.push y id (ZF.up (ZF.push x id) a)) := by
  unfold atPair F.inst F.instN
  rw [substRep,renameRep,renameRep]

theorem pairSucc (t : Num) (x y : Nat) :
    atPair t x y (Rows.successor 0 1) = Rows.successor y x := by
  unfold atPair F.inst F.instN
  rw [subSucc,renSucc,renSucc]
  rfl

def openSuccessor (hi : width t ≤ m) (hx : x < n) (hy : y < n)
    (l : represents t x ∈ Γ) (s : Rows.successor y x ∈ Γ)
    (bad : (represents (.succ t) y).neg ∈ Γ)
    (lemma₀ : successor.bad.neg ∈ Γ) : Der n m Γ := by
  refine openPair (A := represents (.var 0) 1) (B := Rows.successor 0 1)
    (C := represents (.succ (.var 0)) 0) hi hx hy lemma₀ ?_ ?_ ?_
  · rw [pairRep]; exact l
  · rw [pairSucc]; exact s
  · rw [pairRep]; exact bad

def Book.close {n m : Nat} {Γ : Ctx} (b : Book)
    (next : Der n m (b.bad.neg :: Γ)) : { t : Aux.Tree // t.check n m Γ = true } := by
  refine ⟨.cut b.bad b.closed.use next.erase,?_⟩
  rw [Tree.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨Nat.le_trans b.fits.1 (Nat.zero_le _),Nat.le_trans b.fits.2 (Nat.zero_le _)⟩,
    b.closed.checked (List.mem_cons_self ..)⟩,next.checked⟩

def applySuccessor (hi : width t ≤ m) (hx : x < n) (hy : y < n)
    (l : represents t x ∈ Γ) (s : Rows.successor y x ∈ Γ)
    (bad : (represents (.succ t) y).neg ∈ Γ) : { r : Aux.Tree // r.check n m Γ = true } :=
  successor.close (openSuccessor hi hx hy (List.mem_cons_of_mem _ l)
    (List.mem_cons_of_mem _ s) (List.mem_cons_of_mem _ bad) (List.mem_cons_self ..))

end TimeTravelZF.Inaccessible.Induction.Transfer
