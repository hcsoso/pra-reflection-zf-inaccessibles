import TimeTravelZF.ImageInput

/-! Instantiate the bound at the raw input and use the proposed output
to rule out the empty fibre. This yields a representative in the
collection, possibly different from the proposed output. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF TimeTravelZF.Aux.Relation

def lookupCtx (A : Formula) : Ctx :=
  [Collection.hit (Image.skip (D A)) 4 0 5, F.mem 0 5, atPair (D A) 0 2 6,
    (belongsAt 2 4).neg, Image.functional (D A) 5 6]

def lookupCode : ContextP lookupCtx :=
  pushP (hitP 4 0 5) (pushP (atom (.mem 0 5)) (pushP (pairP 0 2 6)
    (pushP (atom (belongsAt 2 4)).neg (pushP (functionalP 5 6) nil))))

def lookup (next : Plan 2 6 lookupCtx) : Plan 2 6 sixthCtx := by
  let old := (atom (.mem 0 6)).conj ((skipP 1 0 7).ex.conj (hitP 5 0 6).neg)
  let inp := atom (.mem 0 5)
  let fibre := skipP 1 0 6
  let hit := hitP 4 0 5
  refine instantiate old (inp.conj (fibre.ex.conj hit.neg)) 0 (by decide)
    (fun A => Collection.instantiate _ 0 5 4 5) (by intro A; simp [sixthCtx, Collection.bound]) ?_
  refine Family.split inp (fibre.ex.conj hit.neg) (fun _ => List.mem_cons_self ..) ?_ ?_
  · exact clash inp (by intro A; simp [sixthCtx]) (fun _ => List.mem_cons_self ..)
  refine Family.split fibre.ex hit.neg (fun _ => List.mem_cons_self ..) ?_ ?_
  · refine instantiate fibre (skipP 0 2 5) 2 (by decide)
      (fun A => Collection.instantiateOutput _ 0 2 5) (fun _ => List.mem_cons_self ..) ?_
    exact clash (skipP 0 2 5) (by intro A; rw [Image.skipPair]; simp [sixthCtx])
      (fun _ => List.mem_cons_self ..)
  refine flip hit (fun _ => List.mem_cons_self ..) ?_
  refine keep lookupCode ?_ next
  intro A Z h
  simp only [lookupCtx, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [sixthCtx]

theorem liftHit (C : Formula) :
    (Collection.hit C 4 0 5).lift = Collection.hit C 5 1 6 := by
  have e : up Nat.succ ∘ args 1 0 6 = args 2 0 7 := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  simp only [Collection.hit, F.lift, F.rename, atPair, F.embed_rename, Formula.rename_comp, e]
  rfl

theorem lookupLift (A : Formula) : (lookupCtx A).map F.lift =
    [Collection.hit (Image.skip (D A)) 5 1 6,F.mem 1 6,atPair (D A) 1 3 7,
      (belongsAt 3 5).neg, Image.functional (D A) 6 7] := by
  simp only [lookupCtx, List.map_cons, List.map_nil, liftHit, liftAt, liftNeg,
    Der.liftBelongs, Image.liftFunctional]
  rfl

def lookupShift : ContextP (fun A => (lookupCtx A).map F.lift) :=
  (pushP (hitP 5 1 6) (pushP (atom (.mem 1 6)) (pushP (pairP 1 3 7)
    (pushP (atom (belongsAt 3 5)).neg (pushP (functionalP 6 7) nil))))).castTo
      (fun A => (lookupLift A).symm)

def fixedProof {a d w : Nat} {Γ : Seq} {Δ : Ctx} (t : Der w 0 Δ)
    (cov : Internal.Stock.SupportedTree t.erase Δ) (sub : ∀ A, ∀ Z ∈ Δ, Z ∈ Γ A)
    (room : w ≤ d := by decide) : Plan a d Γ := fun g =>
  ⟨weakenP (Quote.addr t.erase Δ) g.p,by
    intro k A _
    exact Matrix.import_ok (g.ok A k)
      ⟨t.erase,Tree.moreDepth t.checked (by omega) (Nat.le_refl _),cov,Quote.eval_addr _ _ _⟩ (sub A)⟩

def hitWitness : Der 7 0 [F.mem 0 5,sameAt 3 0,(belongsAt 3 5).neg] :=
  Der.fromWitness (i := 3) (j := 5) (u := 0) (by decide)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

def seventhCtx (A : Formula) : Ctx :=
  [Image.functional (D A) 6 7,F.mem 1 6,atPair (D A) 1 3 7,
    atPair (D A) 1 0 7,(sameAt 3 0).neg]

def seventhCode : ContextP seventhCtx :=
  pushP (functionalP 6 7) (pushP (atom (.mem 1 6)) (pushP (pairP 1 3 7)
    (pushP (pairP 1 0 7) (pushP (atom (sameAt 3 0)).neg nil))))

def hitStep (next : Plan 2 7 seventhCtx) : Plan 2 6 lookupCtx := by
  let x := atom (F.mem 0 5)
  let y := skipP 1 0 6
  refine witness (x.conj y) (fun _ => List.mem_cons_self ..) lookupShift ?_
  refine unpack x y (fun _ => List.mem_cons_self ..) ?_
  refine cut (atom (sameAt 3 0)) (fun _ _ _ => Der.fitSame (by omega) (by omega)) ?_ ?_
  · refine fixedProof hitWitness (Internal.Stock.memberSupport (u := 0) (i := 3) (j := 5) (d := 7)
      (by decide) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ?_
    intro A Z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [lookupLift]
  refine keep seventhCode ?_ next
  intro A Z h
  simp only [seventhCtx, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [lookupLift, Image.skipPair]

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
