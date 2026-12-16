import TimeTravelZF.SeparationProgram

/-! The source set occupies a parameter slot in the filtering predicate.
The collection instruction must skip that slot when it reads the original
two-place relation. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Family
open Arithmetic Arithmetic.Program Coding Stopping Lowering ZF ZF.Bisimulation TimeTravelZF.Aux.Relation

abbrev D (A : Formula) := templates.translate A

def pairP (i j r : Nat) : Term (fun A => atPair (D A) i j r) :=
  ⟨TriggerKeys.embedCode.apply₁ (Schema.atSlots (Schema.relationP i j r)
    (Schema.translated (.proj 0))),by
    intro A k
    have h : (.proj 0 : Program 2).eval (two A.code k) = A.code := rfl
    rw [app₁, Schema.atSlots_eq (Schema.relation_eq i j r) (Schema.translated_eq h),
      TriggerKeys.eval_embedCode]
    rfl⟩

def skipP (i j r : Nat) : Term (fun A => atPair (Image.skip (D A)) i j r) :=
  (pairP i j (r+1)).castTo (fun A => (Image.skipPair (D A) i j r).symm)

def uniqueP (u r : Nat) : Term (fun A => Image.unique (D A) u r) :=
  ((pairP (u+1) 0 (r+1)).imp (atom (sameAt 0 1))).all

def functionalP (a r : Nat) : Term (fun A => Image.functional (D A) a r) :=
  ((atom (belongsAt 0 (a+1))).imp ((pairP 1 0 (r+2)).conj (uniqueP 1 (r+2))).ex).all

def outputP (y a r : Nat) : Term (fun A => Image.output (D A) y a r) :=
  ((atom (belongsAt 0 (a+1))).conj (pairP 0 (y+1) (r+1))).ex

def imageP (a r : Nat) : Term (fun A => Image.imageLaw (D A) a r) :=
  (lhs.iff (outputP 0 (a+2) (r+2))).all

def hitP (q x r : Nat) : Term (fun A => Collection.hit (Image.skip (D A)) q x r) :=
  ((atom (.mem 0 (q+1))).conj (skipP (x+1) 0 (r+1))).ex

def boundP (q a r : Nat) : Term (fun A => Collection.bound (Image.skip (D A)) q a r) :=
  ((atom (.mem 0 (a+1))).conj
    ((skipP 1 0 (r+2)).ex.conj (hitP (q+1) 0 (r+1)).neg)).ex.neg

def filterP : Term (fun A => Selection.body (Image.criterion A)) :=
  (lhs.iff ((atom (belongsAt 0 2)).conj (outputP 0 3 4))).all.castTo
    (fun A => (Image.filterBody A).symm)

def criterionP : Program 2 :=
  let skip := Schema.atSlots (Schema.relationP 0 1 3) (.proj 0)
  fixed 4 (fixed 3 (pairCode.apply₂ (fixedZF 2 (.mem 0 2)) skip))

theorem criterion_eq (A : Formula) (k : Nat) :
    criterionP.eval (two A.code k) = (Image.criterion A).code := by
  have h : (.proj 0 : Program 2).eval (two A.code k) = A.code := rfl
  simp only [criterionP, fixed, app₂, eval_constNat, eval_fixedZF, eval_pairCode,
    Schema.atSlots_eq (Schema.relation_eq 0 1 3) h, eval_nodeCode, Image.criterion,
    Image.skip, Formula.code]

def filterWith (f : Program 2) := f.apply₂ criterionP (succ.apply₁ (.proj 1))

theorem filter_eq (f : Program 2) (A : Formula) (k : Nat) :
    (filterWith f).eval (two A.code k) = f.eval (two (Image.criterion A).code (k+1)) := by
  rw [filterWith, app₂, criterion_eq, app₁, project, last₂]
  rfl

theorem filter_ok {k : Nat} {A : Formula} (sc : A.Scoped (k+2)) :
    Realizes ((filterWith separationBase).eval (two A.code k)) (k+2)
      [(Selection.body (Image.criterion A)).ex.neg] := by
  rw [filter_eq]
  have h := separation_base_ok (k := k+1) (Image.criterionScope sc)
  let e := Image.criterion A
  have eq : Clause.image (Schema.inside (separationTemplate e)) = (Selection.body e).ex := by
    have s := Selection.translate e
    change (Clause.image (Schema.inside (separationTemplate e))).neg.ex.neg =
      (Selection.body e).ex.neg.ex.neg at s
    exact F.neg.inj (F.ex.inj (F.neg.inj s))
  rw [eq] at h
  exact h

def filterProof {Γ : Seq} (bad : ∀ A, (Selection.body (Image.criterion A)).ex.neg ∈ Γ A) :
    Plan 2 2 Γ := fun g =>
  ⟨weakenP (filterWith separationBase) g.p,by
    intro k A sc
    refine Matrix.import_ok (g.ok A k) (filter_ok sc) ?_
    intro Z hz
    cases List.mem_singleton.mp hz
    exact bad A⟩

end TimeTravelZF.Aux.Replay.Numeric.Source.Family
