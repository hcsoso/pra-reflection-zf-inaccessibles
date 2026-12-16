import TimeTravelZF.ImageTerms

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation TimeTravelZF.Aux.Relation

def choose {a d : Nat} {Γ : Seq} {X : Form} (x : Term X)
    (fit : ∀ k (A : Formula), A.Scoped (k+a) → (X A).ex.Fits (k+d) 0)
    (proof : Plan a d (fun A => (X A).ex.neg :: Γ A))
    (liftedX : Term (fun A => (X A).ex.lift))
    (lifted : ContextP (fun A => (Γ A).map F.lift))
    (next : Plan a (d+1) (fun A => X A :: (Γ A).map F.lift)) : Plan a d Γ := by
  refine cut x.ex fit ?_ proof
  refine witness x (fun _ => List.mem_cons_self ..) (pushP liftedX lifted) ?_
  refine keep (pushP x lifted) ?_ next
  intro A Z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)

theorem scopeSkip {A : Formula} {k : Nat} (sc : A.Scoped (k+2)) :
    (Image.skip (D A)).Scoped (k+1+2) :=
  Formula.scoped_rename (templates.preservesScope sc)
    (Image.slotsFit (i := 0) (j := 1) (r := 3) (by omega) (by omega) (by omega))

def collectLeaf (m g : Program 2) :=
  cellP 0 (fixed 19 (pairCode.apply₂ (constNat 2 0) m)) g (constNat 2 0) (constNat 2 0)

theorem collectLeaf_ok {m g : Program 2} {ρ : Fin 2 → Nat} {C : Formula} {Γ : Ctx} {k : Nat}
    (hm : m.eval ρ = C.code) (hg : g.eval ρ = listCode formulaCode Γ)
    (sc : C.Scoped (k+1+2)) (bad : (collect 0 C).neg ∈ Γ) :
    Realizes ((collectLeaf m g).eval ρ) (k+1) Γ := by
  refine ⟨.collection 0 C,?_,Internal.Stock.noLeaves (by rfl),?_⟩
  · simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq, containsAt_iff]
    exact ⟨⟨Nat.succ_pos _,sc⟩,bad⟩
  · simp only [collectLeaf, eval_cellP, fixed, app₂, eval_constNat, hm, hg, eval_pairCode,
      eval_nodeCode, address, instruction]

abbrev bound (A : Formula) := Collection.bound (Image.skip (D A)) 0 1 1

def collectProof {Γ : Seq} : Plan 2 1 (fun A => (bound A).ex.neg :: Γ A) := fun g =>
  ⟨collectLeaf (Schema.collectMatrix (.proj 0)) g.p,by
    intro k A sc
    exact collectLeaf_ok (Schema.collectMatrix_eq (a := .proj 0) (A := A) rfl)
      (g.ok A k) (scopeSkip sc) (List.mem_cons_self ..)⟩

theorem liftCollect (C : Formula) :
    (Collection.bound C 0 1 1).ex.lift = (Collection.bound C 0 2 2).ex := by
  have e : up (up (up Nat.succ)) ∘ args 1 0 3 = args 1 0 4 := by
    funext i
    match i with | 0 | 1 | _+2 => rfl
  simp only [Collection.bound, Collection.hit, F.lift, F.rename, atPair, F.embed_rename,
    Formula.rename_comp, e]
  rfl

def firstCtx (A : Formula) : Ctx :=
  [Image.functional (D A) 0 1, (Image.imageLaw (D A) 0 1).ex.neg]

def secondCtx (A : Formula) : Ctx :=
  [bound A, Image.functional (D A) 1 2, (Image.imageLaw (D A) 1 2).ex.neg]

def firstCode : ContextP firstCtx := pushP (functionalP 0 1) (pushP (imageP 0 1).ex.neg nil)

def secondCode : ContextP secondCtx :=
  pushP (boundP 0 1 1) (pushP (functionalP 1 2) (pushP (imageP 1 2).ex.neg nil))

theorem firstLift (A : Formula) : (firstCtx A).map F.lift =
    [Image.functional (D A) 1 2, (Image.imageLaw (D A) 1 2).ex.neg] := by
  simp only [firstCtx, List.map_cons, List.map_nil, Image.liftFunctional, Image.liftImage]

def collectStep (next : Plan 2 2 secondCtx) : Plan 2 1 firstCtx := by
  refine choose (boundP 0 1 1) ?_ collectProof
    ((boundP 0 2 2).ex.castTo (fun A => (liftCollect _).symm))
    ((pushP (functionalP 1 2) (pushP (imageP 1 2).ex.neg nil)).castTo
      (fun A => (firstLift A).symm)) ?_
  · intro k A sc
    exact Collection.fits (a := 0) (Nat.succ_pos _) (scopeSkip sc)
  refine keep secondCode ?_ next
  intro A Z h
  rw [firstLift]
  exact h

def denied (A : Formula) : Ctx :=
  [((Image.functional (D A) 0 1).imp (Image.imageLaw (D A) 0 1).ex).neg]

def start (next : Plan 2 2 secondCtx) : Plan 2 1 denied := by
  refine flip ((functionalP 0 1).conj (imageP 0 1).ex.neg) (fun _ => List.mem_cons_self ..) ?_
  refine unpack (functionalP 0 1) (imageP 0 1).ex.neg (fun _ => List.mem_cons_self ..) ?_
  refine keep firstCode ?_ (collectStep next)
  intro A Z h
  simp only [firstCtx, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> simp

def replaceBase (next : Plan 2 2 secondCtx) : Out 2 1 denied :=
  start next (pushP ((functionalP 0 1).imp (imageP 0 1).ex).neg nil)

theorem replaceBase_ok (next : Plan 2 2 secondCtx) :
    Schema.AtBase 2 replacementTemplate (replaceBase next).p := by
  intro k A sc
  have e := Image.translate A
  change (Clause.image (Schema.inside (replacementTemplate A))).neg.ex.neg =
    ((Image.functional (D A) 0 1).imp (Image.imageLaw (D A) 0 1).ex).neg.ex.neg at e
  rw [F.neg.inj (F.ex.inj (F.neg.inj e))]
  exact (replaceBase next).ok sc

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
