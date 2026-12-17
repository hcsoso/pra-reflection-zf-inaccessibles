import TimeTravelZF.TripAgreementRenameApplications

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace SlotMap
variable {op : Program 2}

/-- The cutoff is inclusive. A read is indexed by the original slot even
when several such slots are sent to a single position. -/
def args (d b x y : Term n) := pair (pair d b) (pair x y)
def schema (op : Program 2) : Formula 2 :=
  let p : Term 2 := .var 1
  .eq (Env.get (fst (snd p)) (.var 0))
    (Env.get (snd (snd p)) (renameAt op (fst (fst p)) (snd (fst p)) (.var 0)))

def test (op : Program 2) := Test.code (schema op)
def reads (op : Program 2) (m d b x y : Term n) :=
  Inputs.passes (test op) (.unary .succ m) (args d b x y)

def atSlot (op : Program 2) (d b x y i : Term n) :
    Tests Δ (Fin.cases i (Fin.cases (args d b x y) Fin.elim0)) (test op)
      (.eq (Env.get x i) (Env.get y (renameAt op d b i))) := by
  let p := args d b x y
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases p Fin.elim0)
  have h := Test.correct xs (A := schema op) (.eq _ _)
  have left := pairFields.left (Γ := Δ) (pair d b) (pair x y)
  have right := pairFields.right (Γ := Δ) (pair d b) (pair x y)
  have X := mapTwo getDefault ((mapOne .leftCode right).eqTrans (pairFields.left _ _)) (.refl i)
  have Y := mapTwo getDefault ((mapOne .rightCode right).eqTrans (pairFields.right _ _))
    (mapThree (underBinders op) (.refl i)
      ((mapOne .leftCode left).eqTrans (pairFields.left _ _))
      ((mapOne .rightCode left).eqTrans (pairFields.right _ _)))
  have he : (schema op).subst xs = Formula.eq (Env.get (fst (snd p)) i)
      (Env.get (snd (snd p)) (renameAt op (fst (fst p)) (snd (fst p)) i)) := by
    simp only [schema,Env.get,fst,snd,renameAt,xs,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_ternary,Term.subst,Fin.cases_zero]
    rfl
  rw [he] at h
  exact ⟨fun e => h.give (X.eqTrans (e.eqTrans Y.symmEq)),
    fun e => X.symmEq.eqTrans ((h.take e).eqTrans Y)⟩

def lookup (ok : Proof Δ (reads op m d b x y)) (le : Proof Δ (Internal.lower m i)) :
    Proof Δ (.eq (Env.get x i) (Env.get y (renameAt op d b i))) :=
  (atSlot op d b x y i).elim (Inputs.read ok (incBound le))

def build (h : ∀ {P : Formula n} {j : Term n}, Proof (P :: Δ) (Internal.lower m j) →
    Proof (P :: Δ) (.eq (Env.get x j) (Env.get y (renameAt op d b j)))) :
    Proof Δ (reads op m d b x y) := by
  refine Inputs.certify (.impIntro ?_)
  let i := Inputs.witness (test op) (.unary .succ m) (args d b x y)
  exact (atSlot op d b x y i).intro (h (Inst.strip assumeEq))

def lift (m b x a : Term n) : Proof Δ (reads liftIndex m .zero b x (push a x)) := by
  apply build
  intro P j _
  exact (liftedRead x a j b).eqTrans (mapTwo getDefault (.refl _) (Rename.underZero _ _ _).symmEq)

def instanceAt (m b y : Term n) :
    Proof Δ (reads instantiateIndex m .zero b (push (Env.get y b) y) y) := by
  apply build
  intro P j _
  exact (instantiatedRead y b j).eqTrans (mapTwo getDefault (.refl _) (Rename.underZero _ _ _).symmEq)

end SlotMap
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
