import TimeTravelZF.ImageLookup

/-! Both candidate outputs are compared with the same distinguished
output. The uniqueness statement gives two equivalences, not literal
equality of the raw representatives. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation TimeTravelZF.Aux.Relation

def rawProof : Der 7 0 [F.mem 1 6,(belongsAt 1 6).neg] :=
  Der.rawBelongs (i := 1) (j := 6) (by decide) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def chosenCtx (A : Formula) : Ctx :=
  [((atPair (D A) 2 0 8).conj (Image.unique (D A) 2 8)).ex,
    atPair (D A) 1 3 7, atPair (D A) 1 0 7, (sameAt 3 0).neg]

def chosenCode : ContextP chosenCtx :=
  pushP ((pairP 2 0 8).conj (uniqueP 2 8)).ex
    (pushP (pairP 1 3 7) (pushP (pairP 1 0 7) (pushP (atom (sameAt 3 0)).neg nil)))

def functionalStep (next : Plan 2 7 chosenCtx) : Plan 2 7 seventhCtx := by
  let first := (atom (belongsAt 0 7)).imp ((pairP 1 0 9).conj (uniqueP 1 9)).ex
  let memberP := atom (belongsAt 1 6)
  let choice := ((pairP 2 0 8).conj (uniqueP 2 8)).ex
  refine readAll first (memberP.imp choice) 1 (by decide) (fun A => Image.specialize _ 1 6 7)
    (fun _ => List.mem_cons_self ..) ?_
  refine Family.split memberP choice.neg (fun _ => List.mem_cons_self ..) ?_ ?_
  · refine fixedProof rawProof ?_
    intro A Z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [seventhCtx]
  refine flip choice (fun _ => List.mem_cons_self ..) ?_
  refine keep chosenCode ?_ next
  intro A Z h
  simp only [chosenCtx, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [seventhCtx]

theorem shiftChoice (C : Formula) :
    ((atPair C 2 0 8).conj (Image.unique C 2 8)).ex.lift =
    ((atPair C 3 0 9).conj (Image.unique C 3 9)).ex := by
  have e : up Nat.succ ∘ args 2 0 8 = args 3 0 9 := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  have f : up (up Nat.succ) ∘ args 3 0 9 = args 4 0 10 := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  have s : (sameAt 0 1).rename (up (up Nat.succ)) = sameAt 0 1 := by
    unfold sameAt
    rw [F.embed_rename, ObjectTranslation.rename_atom same_scoped]
    rfl
  simp only [F.lift, F.rename, Image.unique, F.all, F.imp, atPair, F.embed_rename,
    Formula.rename_comp, e, f, s]

theorem chosenLift (A : Formula) : (chosenCtx A).map F.lift =
    [((atPair (D A) 3 0 9).conj (Image.unique (D A) 3 9)).ex,
      atPair (D A) 2 4 8,atPair (D A) 2 1 8,(sameAt 4 1).neg] := by
  simp only [chosenCtx, List.map_cons, List.map_nil, shiftChoice, liftAt, Der.liftNotSame]

def chosenShift : ContextP (fun A => (chosenCtx A).map F.lift) :=
  (pushP ((pairP 3 0 9).conj (uniqueP 3 9)).ex
    (pushP (pairP 2 4 8) (pushP (pairP 2 1 8) (pushP (atom (sameAt 4 1)).neg nil)))).castTo
      (fun A => (chosenLift A).symm)

theorem identify_eq (A : Formula) (y : Nat) :
    ((atPair (D A) 3 0 9).imp (sameAt 0 1)).inst y =
    (atPair (D A) 2 y 8).imp (sameAt y 0) := by
  have raw : (sameAt 0 1).inst y = sameAt y 0 := by
    unfold sameAt F.inst
    rw [F.embed_rename, ObjectTranslation.rename_atom same_scoped]
    rfl
  change ((atPair (D A) 3 0 9).inst y).imp ((sameAt 0 1).inst y) = _
  rw [Collection.instantiateOutput (D A) 2 y 8, raw]

def identify {Γ : Seq} (y : Nat) (hy : y < 8)
    (law : ∀ A, Image.unique (D A) 2 8 ∈ Γ A) (pos : ∀ A, atPair (D A) 2 y 8 ∈ Γ A)
    (next : Plan 2 8 (fun A => sameAt y 0 :: Γ A)) : Plan 2 8 Γ := by
  intro g
  let eq := atom (sameAt y 0)
  let p := pairP 2 y 8
  refine readAll ((pairP 3 0 9).imp (atom (sameAt 0 1))) (p.imp eq) y hy
    (fun A => identify_eq A y) law ?_ g
  refine Family.split p eq.neg (fun _ => List.mem_cons_self ..) ?_ ?_
  · exact clash p (fun A => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (pos A)))
      (fun _ => List.mem_cons_self ..)
  refine flip eq (fun _ => List.mem_cons_self ..) ?_
  refine keep (pushP eq g) ?_ next
  intro A Z h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self ..
  · simp [h]

def joinProof : Der 8 0 [sameAt 4 0,sameAt 1 0,(sameAt 4 1).neg] :=
  Der.sameJoin (a := 4) (b := 0) (c := 1) (by decide) (by decide) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

def coincide : Plan 2 7 chosenCtx := by
  refine witness ((pairP 2 0 8).conj (uniqueP 2 8)) (fun _ => List.mem_cons_self ..)
    chosenShift ?_
  refine unpack (pairP 2 0 8) (uniqueP 2 8) (fun _ => List.mem_cons_self ..) ?_
  refine identify 4 (by decide) (by intro A; simp) (by intro A; simp [chosenLift]) ?_
  refine identify 1 (by decide) (by intro A; simp) (by intro A; simp [chosenLift]) ?_
  refine fixedProof joinProof ?_
  intro A Z h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [chosenLift]

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
