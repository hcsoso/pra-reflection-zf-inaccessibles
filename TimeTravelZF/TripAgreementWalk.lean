import TimeTravelZF.TripAgreementInstance

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
/-- The two formulas have separate allowances. The number of enclosing
object binders is the drop in the left allowance. Numerical terms are
checked separately by the numerical projection. -/
def addr (f r g t : Term n) := pair (pair f r) (pair g t)
def world (k s x y : Term n) := pair k (pair s (pair x y))
def board (u : Term n) := fst (snd u)
def saved (u : Term n) := fst (snd (snd u))
def caller (u : Term n) := snd (snd (snd u))

def atoms (f g r u : Term n) :=
  let cmp := matchesAt (board u) (Rename.depth u r) (saved u) (caller u)
  Formula.conj (.imp (Internal.lower (.numeral 2) (hd f))
      (.conj (cmp (lhs f) (lhs g)) (cmp (rhs f) (rhs g))))
    (.conj (.imp (Internal.lower (hd f) (.numeral 3))
      (.imp (Internal.lower (.numeral 4) (hd f)) (cmp (tl f) (tl g))))
      (.imp (.eq (hd f) (.numeral 5)) (cmp (rhs f) (rhs g))))

def branches (f g r t tab : Term n) :=
  let read := fun a b c d => Term.ternary .readTable (addr f r g t) tab (addr a b c d)
  let single := Formula.eq (read (tl f) r (tl g) t) .one
  Formula.conj (.imp (.eq (hd f) (.numeral 8)) single)
    (.conj (.imp (.eq (hd f) (.numeral 9))
      (.conj (.eq (read (lhs f) r (lhs g) t) .one) (.eq (read (rhs f) r (rhs g) t) .one)))
    (.conj (.imp (.eq (hd f) (.numeral 10))
      (.eq (read (tl f) (.unary .pred r) (tl g) (.unary .pred t)) .one))
      (.imp (.eq (hd f) (.numeral 11)) single)))

def localTest (f r g t tab u : Term n) :=
  Formula.conj (.eq (hd f) (hd g)) (.conj (Internal.lower (.numeral 11) (hd f))
    (.conj (atoms f g r u) (branches f g r t tab)))

def schema : Formula 6 := localTest (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
set_option maxHeartbeats 1200000 in
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

def values (f r g t tab u : Term n) : Fin 6 → Term n :=
  Fin.cases f (Fin.cases r (Fin.cases g (Fin.cases t (Fin.cases tab (Fin.cases u Fin.elim0)))))

set_option maxHeartbeats 1600000 in
theorem instantiate (f r g t tab u : Term n) :
    schema.subst (values f r g t tab u) = localTest f r g t tab u := by
  simp only [schema,values,localTest,atoms,branches,addr,board,saved,caller,Occurrence.matchesAt,
    Occurrence.index,agrees,validAt,Env.get,Rename.depth,upper,Internal.lower,count,dots,size,same,
    graph,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_unary,Term.subst_binary,
    Term.subst_ternary,Term.subst_zero,Term.subst_one,Term.numeral,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 3 6 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let i : Program 3 := .proj 0
  .cons (L (L i)) (.cons (R (L i)) (.cons (L (R i)) (.cons (R (R i))
    (.cons (.proj 1) (.cons (.proj 2) .nil)))))
def step : Program 3 := .comp (Test.code schema) fields
def table (f r g t u : Term n) := Term.binary (paramTable step) (addr f r g t) u
def check (f r g t u : Term n) := Formula.eq (.binary (paramCourse step) (addr f r g t) u) .one
def compare (f g s x y : Term n) := check f f g g (world f s x y)
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
