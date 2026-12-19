import TimeTravelZF.BoundaryTITransferInstances
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)

variable {n m x y : Nat} {Γ : Ctx} {i j : Num}

def outer (i : Num) (A : F) := A.substN (under (ZF.push i Signed.Term.var))

def two (i j : Num) (a : Num) :=
  subTerm (ZF.push j Signed.Term.var) (subTerm (under (ZF.push i Signed.Term.var)) a)

theorem twoLeft (i j : Num) : two i j (.var 1) = i := reopenTerm j i
theorem twoRight (i j : Num) : two i j (.var 0) = j := rfl

theorem twoRep (i j : Num) (x y a : Nat) (u : Num) :
    atPair j x y (outer i (represents u a)) =
    represents (two i j u) (ZF.push y id (ZF.up (ZF.push x id) a)) := by
  unfold outer
  rw [substRep,pairRep]
  rfl

theorem subTest (t : Rows.Test) (σ : Nat → Num) (x y : Nat) :
    (t.objTest x y).substN σ = t.objTest x y := by
  cases t <;> simp only [Test.objTest,sameAt,belongsAt,substEmbed]

theorem renTest (t : Rows.Test) (σ : Nat → Nat) (x y : Nat) :
    (t.objTest x y).rename σ = t.objTest (σ x) (σ y) := by
  cases t
  · exact renameSameAt ..
  · exact Agreement.renameBelongs ..

theorem pairTest (t : Rows.Test) (i j : Num) (x y : Nat) :
    atPair j x y (outer i ((t.objTest 1 0).iff (t.numTest (.var 1) (.var 0)))) =
      (t.objTest x y).iff (t.numTest i j) := by
  have a : subTerm (ZF.push j Signed.Term.var)
      (subTerm (under (ZF.push i Signed.Term.var)) (.var 1)) = i := twoLeft i j
  cases t <;> simp only [atPair,outer,F.inst,F.instN,F.iff,F.imp,Test.numTest,F.substN,
    F.rename,subTest,renTest,a] <;> rfl

def openComparison (t : Rows.Test) (hi : width i ≤ m) (hj : width j ≤ m)
    (hx : x < n) (hy : y < n) (l : represents i x ∈ Γ) (r : represents j y ∈ Γ)
    (bad : ((t.objTest x y).iff (t.numTest i j)).neg ∈ Γ)
    (h : (comparison t).bad.neg ∈ Γ) : Der n m Γ := by
  let A := represents (.var 1) 1
  let B := represents (.var 0) 0
  let C := (t.objTest 1 0).iff (t.numTest (.var 1) (.var 0))
  refine instanceN (A := failure A B C) hi h ?_
  refine openPair (A := outer i A) (B := outer i B) (C := outer i C) hj hx hy
    (List.mem_cons_self ..) ?_ ?_ ?_
  · unfold A; rw [twoRep,twoLeft]; exact List.mem_cons_of_mem _ l
  · unfold B; rw [twoRep,twoRight]; exact List.mem_cons_of_mem _ r
  · unfold C; rw [pairTest]; exact List.mem_cons_of_mem _ bad

end TimeTravelZF.Inaccessible.Induction.Transfer
