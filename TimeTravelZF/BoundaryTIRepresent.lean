import TimeTravelZF.BoundaryTITransfer
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)

def existence : Book := by
  let A := represents (.var 0) 0
  refine bookOf (.exN (.neg (.ex A))) (by decide) ?_
  refine witnessN (List.mem_cons_self ..) (chooseRep (i := .var 0) (by decide) ?_)
  have fixed : (F.neg (.ex A)).lift = .neg (.ex A) := by
    simp only [A,F.lift,F.rename,renameRep]; rfl
  have h : (F.neg (.ex A)).lift ∈ ((F.neg (.ex A)) :: [F.liftN (.exN (.neg (.ex A)))]).map F.lift :=
    upMem (List.mem_cons_self ..)
  rw [fixed] at h
  refine instanceAt (i := 0) (A := A) (by decide) (List.mem_cons_of_mem _ h) ?_
  have e : A.inst 0 = A := by unfold A; rw [F.inst,renameRep]; rfl
  rw [e]
  exact clash (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

def omega : Book := by
  let A := leastInductive 1
  let B := (belongsAt 0 1).iff (hasIndex 0)
  refine bookOf (.ex (.ex (.conj A B.neg))) (by decide) ?_
  refine witness (List.mem_cons_self ..) (witness (List.mem_cons_self ..)
    (unpack (List.mem_cons_self ..) ?_))
  exact coverage (x := 0) (w := 1) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def inside : Book := by
  let A := inductiveSet 1
  let B := represents (.var 0) 0
  let C := belongsAt 0 1
  refine bookOf (failure A B C) (by decide) ?_
  refine witnessN (List.mem_cons_self ..) (witness (List.mem_cons_self ..)
    (witness (List.mem_cons_self ..) (unpack (List.mem_cons_self ..)
      (unpack (List.mem_cons_self ..) ?_))))
  exact representedMember (i := .var 0) (x := 0) (w := 1) (by decide) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

def comparison (t : Rows.Test) : Book := by
  let A := represents (.var 1) 1
  let B := represents (.var 0) 0
  let C := (t.objTest 1 0).iff (t.numTest (.var 1) (.var 0))
  refine bookOf (.exN (failure A B C)) (by cases t <;> decide) ?_
  refine witnessN (List.mem_cons_self ..) (witnessN (List.mem_cons_self ..)
    (witness (List.mem_cons_self ..) (witness (List.mem_cons_self ..)
      (unpack (List.mem_cons_self ..) (unpack (List.mem_cons_self ..) ?_)))))
  exact t.onRepresentatives (i := .var 1) (j := .var 0) (x := 1) (y := 0)
    (by decide) (by decide) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end TimeTravelZF.Inaccessible.Induction.Transfer
