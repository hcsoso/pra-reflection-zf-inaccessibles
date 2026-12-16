import TimeTravelZF.DenyFreeze

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Denials
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def rank (x : Term n) := Term.unary gradeCode x
def readArg := readTable.apply₃ (.proj 0 : Program 2) (.proj 1) (bodyP (.proj 0))
def gradeStep : Program 2 :=
  ifLt hdP (constNat 2 8) (constNat 2 0)
    (ifLt hdP (constNat 2 9) (add.apply₂ readArg (constNat 2 1))
      (ifLt hdP (constNat 2 10) (maximum (readChild .leftCode) (readChild .rightCode)) readArg))

def args (x : Term n) : Fin 2 → Term n :=
  Fin.cases x (Fin.cases (.unary (table gradeStep) x) Fin.elim0)

def gradeOpen (x : Term n) : Proof Δ (.eq (rank x) (.app gradeStep (args x))) :=
  Unary.courseEq gradeStep x

def tag (j : Nat) (a : Term n) :
    Proof Δ (.eq (.app hdP (args (tagTerm j a))) (.numeral j)) :=
  (firstEq (u := .proj 0) (.equation (.proj 0 _))).eqTrans (headEq _ _)

def body (j : Nat) (a : Term n) :
    Proof Δ (.eq (.app readArg (args (tagTerm j a))) (rank a)) := by
  let ys := args (tagTerm j a)
  have e : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm j a)) := .equation (.proj 0 ys)
  exact (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys))
    ((moreEq e).eqTrans (tailEq _ _))).eqTrans (Unary.readBody gradeStep _ _)

def negRank (f : Term n) : Proof Δ (.eq (rank (neg f)) (required f)) := by
  have h := tag (Δ := Δ) 8 f
  exact (gradeOpen _).eqTrans (skipLt 8 0 _ h (takeLt 8 _ h (incEq (body 8 f))))

def pairRank (a b : Term n) :
    Proof Δ (.eq (rank (tagTerm 9 (pair a b))) (larger (rank a) (rank b))) := by
  let ys := args (tagTerm 9 (pair a b))
  have h := tag (Δ := Δ) 9 (pair a b)
  have e : Proof Δ (.eq (.app (.proj 0) ys) (tagTerm 9 (pair a b))) := .equation (.proj 0 ys)
  have data := (moreEq e).eqTrans (tailEq _ _)
  have l := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have first := (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys)) l).eqTrans
    (leftRead gradeStep _ _ _)
  have second := (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys)) r).eqTrans
    (rightRead gradeStep _ _ _)
  exact (gradeOpen _).eqTrans (skipLt 8 1 _ h (skipLt 9 0 _ h
    (takeLt 9 _ h (maximumEq first second))))

def binderRank (j : Nat) (a : Term n) :
    Proof Δ (.eq (rank (tagTerm (10+j) a)) (rank a)) := by
  have h := tag (Δ := Δ) (10+j) a
  have h₈ : Proof Δ (.eq (.app hdP (args (tagTerm (10+j) a))) (.numeral (8+(2+j)))) := by
    rw [← Nat.add_assoc]; exact h
  have h₉ : Proof Δ (.eq (.app hdP (args (tagTerm (10+j) a))) (.numeral (9+(1+j)))) := by
    rw [← Nat.add_assoc]; exact h
  exact (gradeOpen _).eqTrans (skipLt 8 (2+j) _ h₈ (skipLt 9 (1+j) _ h₉
    (skipLt 10 j _ h (body _ _))))

end TreeScan.Travel.Denials

end TimeTravelZF.Aux.Replay.Numeric.Internal
