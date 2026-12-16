import TimeTravelZF.LinkLiftTree

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Retype
def binaryMap (q : Program 1) : Program 2 := q.apply₁ (.proj 0)
def mapLaw (q : Program 1) : Law where
  claim g _ _ := .eq (imageOf q g) (mapped (binaryMap q) g .zero)
  free _ _ _ := .eq _ _
  subst := by intros; simp only [Formula.subst,imageOf,mapped,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def mapEq (q : Program 1) (x : Term n) :
    Proof Δ (.eq (.binary (binaryMap q) x .zero) (.unary q x)) := by
  let ys : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  exact unaryComp q (.proj 0) ys (.equation (.proj 0 ys))

def mapRules (q : Program 1) : (mapLaw q).Rules where
  nil _ _ := (imageNil q).eqTrans (mappedNil _ _).symmEq
  cons := by
    intro n Γ x g a b ih
    exact (imageCons q x g).eqTrans ((mapTwo .nodeCode (mapEq q x).symmEq ih).eqTrans
      (mappedCons _ _ _ _).symmEq)

def asMap (q : Program 1) (g : Term n) :
    Proof Δ (.eq (imageOf q g) (mapped (binaryMap q) g .zero)) :=
  (mapLaw q).prove (mapRules q) g .zero .zero

def length (q : Program 1) (g : Term n) : Proof Δ (.eq (size (imageOf q g)) (size g)) :=
  (mapOne Lists.size (asMap q g)).eqTrans
    (.conjRight ((sizeLaw (binaryMap q)).prove (sizeRules _) g .zero .zero))

def atPosition (q : Program 1) (lt : Proof Δ (inRange g i)) :
    Proof Δ (.eq (Env.get (imageOf q g) i) (.unary q (Env.get g i))) :=
  (Env.readMap (asMap q g) i).eqTrans
    ((Inputs.value (mappedSlot (binaryMap q) .zero (available lt))).eqTrans (mapEq _ _))

def liftCode : Program 1 :=
  let c : Program 1 := .proj 0
  let form := leftCode.apply₁ (tagP c)
  (paramCourse step).apply₂ (pairCode.apply₂ c (Commute.targetLift.apply₁ form)) (.zero 1)

def liftEq (c : Term n) :
    Proof Δ (.eq (.unary liftCode c) (tree c (.unary Commute.targetLift (formula c)))) := by
  let ys : Fin 1 → Term n := Fin.cases c Fin.elim0
  have root : Proof Δ (.eq (.app (.proj 0) ys) c) := .equation (.proj 0 ys)
  have form := unaryComp .leftCode _ ys (firstEq root)
  exact binaryComp (paramCourse step) _ (.zero 1) ys
    (binaryComp .pairCode _ _ ys root (unaryComp Commute.targetLift _ ys form)) (.equation (.zero ys))

def liftRow (old : Proof Δ (row testRow (pair (world N p s) (pair log k)) f x c)) :
    Proof Δ (row testRow (pair (world N p s) (pair log k)) (.unary Commute.targetLift f) x
      (.unary liftCode c)) := by
  have ok := (Test.correct _ freeRow).take ((rowEq _ _ _ _ _).symmEq.eqTrans old)
  rw [instRow] at ok
  have eq := Proof.conjLeft (identify (Proof.conjLeft ok))
  have out := retype ok (Links.join (formulaEq eq.symmEq) (Vault.liftCompatible _))
  have done := Transport.replaceTree (liftEq c)
    (relabel (mapOne Commute.targetLift eq) (.refl _) out)
  rw [← instRow] at done
  exact (rowEq _ _ _ _ _).eqTrans ((Test.correct _ freeRow).give done)
end Retype
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
