import TimeTravelZF.ImageComparison

/-! Moving the input to a raw representative keeps the output at slot two.
The matrix traversal must preserve both that slot and all parameters. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation TimeTravelZF.Aux.Relation

def changeInput {Γ : Seq} (eq : ∀ A, sameAt 1 0 ∈ Γ A)
    (pos : ∀ A, atPair (D A) 1 2 6 ∈ Γ A)
    (next : Plan 2 6 (fun A => atPair (D A) 0 2 6 :: Γ A)) : Plan 2 6 Γ := by
  refine cut (pairP 0 2 6) ?_ next ?_
  · intro k A sc
    exact F.embed_fits (Formula.scoped_rename (templates.preservesScope sc)
      (Image.slotsFit (k := k) (i := 0) (j := 2) (r := 6) (by omega) (by omega) (by omega))) _
  intro g
  let src := fun i => Schema.atSlots (Schema.relationP i 2 6) (.proj 0)
  refine ⟨Schema.compareWith Matrix.matrixP (src 1) (src 0) g.p 1 0,?_⟩
  intro k A sc
  have h : (.proj 0 : Program 2).eval (two A.code k) = A.code := rfl
  have fit (i : Nat) (hi : i ≤ 1) := Image.slotsFit (n := k+6) (k := k)
    (i := i) (j := 2) (r := 6) (by omega) (by omega) (by omega)
  have e (i : Nat) : Clause.image (A.rename (args i 2 6)) = atPair (D A) i 2 6 :=
    congrArg F.embed (templates.rename A _)
  refine Schema.compare_ok (Schema.atSlots_eq (Schema.relation_eq 1 2 6) h)
    (Schema.atSlots_eq (Schema.relation_eq 0 2 6) h) (g.ok A k)
    (Matrix.renamed A sc _ _ (fit 1 (by decide)) (fit 0 (by decide)) ?_)
    (List.mem_cons_of_mem _ (eq A)) ?_ ?_
  · rintro (_|i) _
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl rfl
  · rw [e]; exact List.mem_cons_of_mem _ (pos A)
  · rw [e]; exact List.mem_cons_self ..

theorem liftOutput (C : Formula) (y a r : Nat) :
    (Image.output C y a r).lift = Image.output C (y+1) (a+1) (r+1) := by
  have e : up Nat.succ ∘ args 0 (y+1) (r+1) = args 0 (y+2) (r+2) := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  simp only [Image.output, F.lift, F.rename, Agreement.renameBelongs, atPair,
    F.embed_rename, Formula.rename_comp, e]
  rfl

theorem fourthLift (A : Formula) : (fourthCtx A).map F.lift =
    [Image.output (D A) 1 4 5,(belongsAt 1 3).neg,
      Collection.bound (Image.skip (D A)) 3 4 4,Image.functional (D A) 4 5] := by
  simp only [fourthCtx, List.map_cons, List.map_nil, liftOutput, liftNeg,
    Der.liftBelongs, Collection.liftBound, Image.liftFunctional]

def fourthShift : ContextP (fun A => (fourthCtx A).map F.lift) :=
  (pushP (outputP 1 4 5) (pushP (atom (belongsAt 1 3)).neg
    (pushP (boundP 3 4 4) (pushP (functionalP 4 5) nil)))).castTo
    (fun A => (fourthLift A).symm)

def fifthCtx (A : Formula) : Ctx :=
  [belongsAt 0 4,atPair (D A) 0 1 5,(belongsAt 1 3).neg,
    Collection.bound (Image.skip (D A)) 3 4 4,Image.functional (D A) 4 5]

def fifthCode : ContextP fifthCtx :=
  pushP (atom (belongsAt 0 4)) (pushP (pairP 0 1 5) (pushP (atom (belongsAt 1 3)).neg
    (pushP (boundP 3 4 4) (pushP (functionalP 4 5) nil))))

theorem fifthLift (A : Formula) : (fifthCtx A).map F.lift =
    [belongsAt 1 5,atPair (D A) 1 2 6,(belongsAt 2 4).neg,
      Collection.bound (Image.skip (D A)) 4 5 5,Image.functional (D A) 5 6] := by
  simp only [fifthCtx, List.map_cons, List.map_nil, liftAt, liftNeg, Der.liftBelongs,
    Collection.liftBound, Image.liftFunctional]

def fifthShift : ContextP (fun A => (fifthCtx A).map F.lift) :=
  (pushP (atom (belongsAt 1 5)) (pushP (pairP 1 2 6) (pushP (atom (belongsAt 2 4)).neg
    (pushP (boundP 4 5 5) (pushP (functionalP 5 6) nil))))).castTo
    (fun A => (fifthLift A).symm)

def sixthCtx (A : Formula) : Ctx :=
  [F.mem 0 5,atPair (D A) 0 2 6,(belongsAt 2 4).neg,
    Collection.bound (Image.skip (D A)) 4 5 5,Image.functional (D A) 5 6]

def sixthCode : ContextP sixthCtx :=
  pushP (atom (.mem 0 5)) (pushP (pairP 0 2 6) (pushP (atom (belongsAt 2 4)).neg
    (pushP (boundP 4 5 5) (pushP (functionalP 5 6) nil))))

def inputStep (next : Plan 2 6 sixthCtx) : Plan 2 4 fourthCtx := by
  let x := atom (belongsAt 0 4)
  let y := pairP 0 1 5
  refine witness (x.conj y) (fun _ => List.mem_cons_self ..) fourthShift ?_
  refine unpack x y (fun _ => List.mem_cons_self ..) ?_
  refine keep fifthCode ?_ ?_
  · intro A Z h
    rw [fourthLift]
    simp only [fifthCtx, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  refine member 4 (fun _ => List.mem_cons_self ..) fifthShift ?_
  refine changeInput (by intro A; simp) (by intro A; simp [fifthLift]) ?_
  refine keep sixthCode ?_ next
  intro A Z h
  rw [fifthLift]
  simp only [sixthCtx, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
