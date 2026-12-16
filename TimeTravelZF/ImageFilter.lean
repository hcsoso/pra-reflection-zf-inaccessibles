import TimeTravelZF.ImageCollection

/-! After the collection set and filtered set have both been introduced,
the source set is at index two. The two output predicates must agree
even though one was built by Separation with an extra parameter. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF TimeTravelZF.Aux.Relation

theorem liftedFilter (A : Formula) :
    (Selection.body (Image.criterion A)).ex.lift =
    ((belongsAt 0 1).iff ((belongsAt 0 3).conj (Image.output (D A) 0 4 5))).all.ex := by
  have e : up (up (up Nat.succ)) ∘ args 0 1 5 = args 0 1 6 := by
    funext i
    match i with | 0 | 1 | _+2 => rfl
  rw [Image.filterBody]
  simp only [F.lift, F.all, F.iff, F.imp, F.rename, Agreement.renameBelongs,
    Image.output, atPair, F.embed_rename, Formula.rename_comp, e]
  rfl

def filterLift : Term (fun A => (Selection.body (Image.criterion A)).ex.lift) :=
  (lhs.iff ((atom (belongsAt 0 3)).conj (outputP 0 4 5))).all.ex.castTo
    (fun A => (liftedFilter A).symm)

theorem shiftedImage (A : Formula) :
    (Image.imageLaw (D A) 1 2).rename (up Nat.succ) = Image.imageLaw (D A) 2 3 := by
  have e : up (up (up Nat.succ)) ∘ args 0 1 5 = args 0 1 6 := by
    funext i
    match i with | 0 | 1 | _+2 => rfl
  simp only [Image.imageLaw, F.all, F.iff, F.imp, F.rename, Agreement.renameBelongs,
    Image.output, atPair, F.embed_rename, Formula.rename_comp, e]
  rfl

theorem secondLift (A : Formula) : (secondCtx A).map F.lift =
    [Collection.bound (Image.skip (D A)) 1 2 2, Image.functional (D A) 2 3,
      (Image.imageLaw (D A) 2 3).ex.neg] := by
  simp only [secondCtx, bound, List.map_cons, List.map_nil, Collection.liftBound,
    Image.liftFunctional, liftNeg]
  rw [← shiftedImage]
  rfl

def secondShift : ContextP (fun A => (secondCtx A).map F.lift) :=
  (pushP (boundP 1 2 2) (pushP (functionalP 2 3) (pushP (imageP 2 3).ex.neg nil))).castTo
    (fun A => (secondLift A).symm)

def thirdCtx (A : Formula) : Ctx :=
  [Selection.body (Image.criterion A),(Image.imageLaw (D A) 1 2).neg,
    Collection.bound (Image.skip (D A)) 1 2 2,Image.functional (D A) 2 3]

def thirdCode : ContextP thirdCtx :=
  pushP filterP (pushP (imageP 1 2).neg (pushP (boundP 1 2 2) (pushP (functionalP 2 3) nil)))

def filterStep (next : Plan 2 3 thirdCtx) : Plan 2 2 secondCtx := by
  refine choose filterP ?_ (filterProof (fun _ => List.mem_cons_self ..)) filterLift secondShift ?_
  · intro k A sc
    have h := Image.filterFits (n := 0) sc
    rw [Nat.zero_add] at h
    exact h
  refine instantiate (imageP 2 3) (imageP 1 2) 0 (by decide) ?_ ?_ ?_
  · intro A
    rw [← shiftedImage]
    exact Der.cancel _
  · intro A
    rw [secondLift]
    simp
  refine keep thirdCode ?_ next
  intro A Z h
  rw [secondLift]
  simp only [thirdCtx, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem filter_prefix (next : Plan 2 3 thirdCtx)
    {p : Nat} (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) (i : Nat) :
    let c := Schema.compiled separationBase (replaceBase (filterStep next)).p
    let n := (budgetWith c).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode (strategyWith c)).eval (three i n p))) = 1 :=
  replacement_prefix (replaceBase_ok (filterStep next)) ok i

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
