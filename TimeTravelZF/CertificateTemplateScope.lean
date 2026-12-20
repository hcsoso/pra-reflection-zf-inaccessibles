import TimeTravelZF.CertificateTemplateFrame

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {Γ : List (Formula m)}
variable {A B : Formula m} {w g a b t p q : Term n}

def emptyShift : Proof Δ (.eq (outerCtx (Term.zero : Term n)) .zero) := by
  let xs := atRow Shift.contextStep (Term.zero : Term n)
  exact (Unary.courseEq Shift.contextStep _).eqTrans
    (takeZero _ (.zero 2) _ xs (root _ _) (.equation (.zero xs)))

def extendShift (a g : Term n) :
    Proof Δ (.eq (outerCtx (cons a g)) (cons (raisedGoal a) (outerCtx g))) := by
  let s := Shift.contextStep
  let xs := atRow s (cons a g)
  have i := root (Δ := Δ) s (cons a g)
  have u := binaryComp Shift.form _ (.zero 2) xs (MP.left i) (.equation (.zero xs))
  have v := (ternaryComp .readTable _ _ _ xs i (tableAt s _) (MP.right i)).eqTrans
    (TreeScan.readBelow s (nodeRightGap a g))
  exact (Unary.courseEq s _).eqTrans
    (takeSucc _ (.zero 2) _ xs (i.eqTrans (nodeEq _ _)) (pairAt u v))

structure Ambient (Δ : List (Formula n)) (w : Term n) where
  tail : Nat → Term n
  valid : ∀ d, Proof Δ (envOk (Pattern.width w d) (tail d))
  shift : ∀ d, Proof Δ (.eq (outerCtx (tail d)) (tail (d+1)))

def Ambient.empty (Δ : List (Formula n)) (w : Term n) : Ambient Δ w :=
  ⟨fun _ => .zero,fun _ => nilEnv _,fun _ => emptyShift⟩

def Ambient.up (G : Ambient Δ w) : Ambient Δ (.unary .succ w) where
  tail d := G.tail (d+1)
  valid d := by rw [Pattern.widthNext]; exact G.valid (d+1)
  shift d := G.shift (d+1)

variable {C : Encoding n} {S : Scope C Δ} {e : C.E m}

/-- Equations proved inside the arithmetic that checks the generated proof. -/
structure Binders (S : Scope C Δ) where
  weaken : ∀ {m} {e : C.E m} {w}, S.Valid e w → ∀ A : Formula m,
    Proof Δ (.eq (C.form (C.push e) A.weaken) (raisedGoal (C.form e A)))
  inst : ∀ {m} {e : C.E m} {w}, S.Valid e w → ∀ (A : Formula (m+1)) (t : Term m),
    Proof Δ (.eq (C.form e (A.instantiate t)) (instanceOf (C.form (C.push e) A) (C.expr e t)))

def Binders.shift (L : Binders S) (v : S.Valid e w) (G : Ambient Δ w) (Γ : List (Formula m)) :
    Proof Δ (.eq (C.stack (C.push e) (G.up.tail 0) (Γ.map Formula.weaken))
      (outerCtx (C.stack e (G.tail 0) Γ))) := by
  match Γ with
  | [] => exact (G.shift 0).symmEq
  | A :: Γ =>
    exact (mapTwo .nodeCode (L.weaken v A) (shift L v G Γ)).eqTrans (extendShift _ _).symmEq

def Output (C : Encoding n) (e : C.E m) (G : Ambient Δ w)
    (Γ : List (Formula m)) (A : Formula m) :=
  Row Δ w (C.stack e (G.tail 0) Γ) (C.form e A)

def Binders.universal (L : Binders S) (v : S.Valid e w) (G : Ambient Δ w)
    {X : Formula (m+1)} (child : Output C (C.push e) G.up (Γ.map Formula.weaken) X) :
    Output C e G Γ (.all X) := by
  have h := Row.context child (L.shift v G Γ)
  exact ⟨_,everyRow (S.env v (G.valid 0) Γ) (S.syntaxOk (S.extend v) X) h.check⟩

def Binders.specialize (L : Binders S) (v : S.Valid e w) (G : Ambient Δ w)
    {X : Formula (m+1)} (t : Term m) (child : Output C e G Γ (.all X)) :
    Output C e G Γ (X.instantiate t) := by
  have eq := L.inst v X t
  have ok := Translation.moveWell eq.symmEq (S.syntaxOk v (X.instantiate t))
  exact Row.cast ⟨_,specializeRow (S.env v (G.valid 0) Γ) ok (S.term v t) child.check⟩ eq.symmEq

def Binders.witness (L : Binders S) (v : S.Valid e w) (G : Ambient Δ w)
    {X : Formula (m+1)} (t : Term m) (child : Output C e G Γ (X.instantiate t)) :
    Output C e G Γ (.ex X) := by
  have h := Row.cast child (L.inst v X t)
  exact ⟨_,packRow (S.env v (G.valid 0) Γ) (S.syntaxOk (S.extend v) X) (S.term v t) h.check⟩

def Binders.eliminate (L : Binders S) (v : S.Valid e w) (G : Ambient Δ w)
    {X : Formula (m+1)} (major : Output C e G Γ (.ex X))
    (minor : Output C (C.push e) G.up (X :: Γ.map Formula.weaken) B.weaken) :
    Output C e G Γ B := by
  have h := Row.context (Row.cast minor (L.weaken v B))
    (mapTwo .nodeCode (.refl (C.form (C.push e) X)) (L.shift v G Γ))
  exact ⟨_,casesRow (S.env v (G.valid 0) Γ) (S.syntaxOk v B) major.check h.check⟩

end TimeTravelZF.Arithmetic.Certificate.Template
