import TimeTravelZF.CheckMatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

namespace Test
variable {m ar : Nat}

def pack : {j : Nat} → (Fin j → Program m) → Arguments m j
  | 0, _ => .nil
  | j+1, f => .cons (f 0) (pack (j := j) (fun i => f i.succ))

theorem unpack (σ : Fin m → Term n) (f : Fin ar → Program m) (i : Fin ar) :
    argumentTerms σ (pack f) i = Term.app (f i) σ := by
  induction ar with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun j => f j.succ) j

def term : Term m → Program m
  | .var i => .proj i
  | .app f args => .comp f (pack (fun i => term (args i)))

def termEq (σ : Fin m → Term n) (a : Term m) :
    Proof Δ (.eq (.app (term a) σ) (a.subst σ)) := by
  match a with
  | .var i => exact .equation (.proj i σ)
  | .app f args =>
    let ps := fun i => term (args i)
    refine Proof.replaceArgs (f := f) (xs := argumentTerms σ (pack ps))
      (ys := fun i => (args i).subst σ) (.equation (.comp _ _ σ)) ?_
    intro i
    rw [unpack]
    exact termEq σ (args i)

def code : Formula m → Program m
  | .falsum => constNat m 0
  | .eq a b => equalP (term a) (term b)
  | .conj a b => andP (code a) (code b)
  | .imp a b => ifOne (code a) (code b) (constNat m 1)
  | .all _ | .ex _ => constNat m 0

def plain : Formula m → Prop
  | .falsum | .eq _ _ => True
  | .conj a b | .imp a b => plain a ∧ plain b
  | .all _ | .ex _ => False

theorem plainOf {A : Formula m} (h : QuantifierFree A) : plain A := by
  induction h with
  | falsum | eq => trivial
  | conj _ _ a b | imp _ _ a b => exact ⟨a,b⟩

structure Reflects (σ : Fin m → Term n) (q : Program m) (A : Formula n) where
  give : ∀ {Γ : List (Formula n)}, Proof Γ A → Proof Γ (.eq (.app q σ) .one)
  take : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.app q σ) .one) → Proof Γ A

variable {σ : Fin m → Term n} {q r : Program m} {A B : Formula n}

def equality (σ : Fin m → Term n) (a b : Term m) :
    Reflects σ (equalP (term a) (term b)) (.eq (a.subst σ) (b.subst σ)) where
  give h := Orient.equalYes ((termEq σ a).eqTrans h) (termEq σ b)
  take := by
    intro Γ h
    refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
    exact .impElim (Orient.equalNo (termEq σ a) (termEq σ b) (.logical (.premise .zero)))
      (PRA.under _ h)

def both (a : Reflects σ q A) (b : Reflects σ r B) :
    Reflects σ (andP q r) (.conj A B) where
  give h := Orient.selectYes (a.give (.conjLeft h)) (b.give (.conjRight h))
  take := by
    intro Γ h
    refine Orient.split (.eq (.app q σ) .one) ?_ ?_
    · have yes : Proof (.eq (.app q σ) .one :: Γ) (.eq (.app q σ) .one) := assumeEq
      exact .conjIntro (a.take yes) (b.take
        ((Orient.selectYes (v := constNat m 0) yes (.refl _)).symmEq.eqTrans (PRA.under _ h)))
    · have no : Proof ((Formula.eq (.app q σ) .one).neg :: Γ) (Formula.eq (.app q σ) .one).neg :=
        .logical (.premise .zero)
      exact .absurd (.impElim (.succNotZero .zero)
        ((PRA.under _ h.symmEq).eqTrans (Orient.selectNo no (numeralEquation σ 0))))

end Test

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
