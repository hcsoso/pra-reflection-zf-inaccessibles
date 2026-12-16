import TimeTravelZF.CheckFormula

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

namespace Annotation
def keyDot (t : Term n) := fst (t)
def markDot (t : Term n) := fst (snd (t))
def origin (t : Term n) := fst (snd (snd (t)))
def keyData (t : Term n) := fst (snd (snd (snd (t))))
def markData (t : Term n) := fst (snd (snd (snd (snd (t)))))
def page (t : Term n) := fst (snd (snd (snd (snd (snd (t))))))
def pivot (t : Term n) := fst (snd (snd (snd (snd (snd (snd (t)))))))
def counter (t : Term n) := fst (snd (snd (snd (snd (snd (snd (snd (t))))))))
def left (t : Term n) := fst (snd (snd (snd (snd (snd (snd (snd (snd (t)))))))))
def frame (t : Term n) := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (t))))))))))
def deps (t : Term n) := snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (t))))))))))

def evidence (t : Term n) :=
  denial (keyDot t) (markDot t) (Exit.branch (counter t) (frame t)) (deps t)

def claim (N p s f x t : Term n) :=
  Formula.conj (.eq x (evidence t)) (Denials.usable N p s (keyDot t) (markDot t)
    (origin t) (keyData t) (markData t) (page t) (pivot t) (counter t) f (left t))

def template : Formula 6 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

theorem free : QuantifierFree template := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

def values (N p s f x t : Term n) : Fin 6 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases f (Fin.cases x (Fin.cases t Fin.elim0)))))

set_option maxHeartbeats 800000 in
theorem instantiate (N p s f x t : Term n) :
    template.subst (values N p s f x t) = claim N p s f x t := by
  simp only [template,values,claim,evidence,keyDot,markDot,origin,keyData,markData,page,pivot,counter,left,frame,deps,
    Denials.usable,Denials.record,Denials.live,Denials.held,Travel.slot,tableAt,compiledTable,
    part,tailAt,entries,drop,cat,Internal.lower,required,cost,reserve,plus,depth,demand,summary,
    width,dots,same,graph,stamp,credit,history,snoc,size,denial,Env.frozen,Exit.branch,push,
    fst,snd,pair,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,
    Term.numeral,Term.subst,Fin.cases_zero]
  rfl

def world (N p s : Term n) := pair N (pair p s)
def fields : Arguments 2 6 :=
  let L := fun a : Program 2 => leftCode.apply₁ a
  let R := fun a : Program 2 => rightCode.apply₁ a
  let data : Program 2 := .proj 0
  let env : Program 2 := .proj 1
  .cons (L env) (.cons (L (R env)) (.cons (R (R env)) (.cons (bodyP (L data))
    (.cons (L (R data)) (.cons (R (R data)) .nil)))))

def guardP : Program 2 := equalP (tagP (leftCode.apply₁ (.proj 0))) (constNat 2 8)
def payload : Program 2 := .comp (Test.code template) fields
def test : Program 2 := ifOne guardP payload (constNat 2 1)

def guardEq (s f x t : Term n) :
    Proof Δ (.eq (.app guardP (args s (neg f) x t)) .one) := by
  let ys := args s (neg f) x t
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair (neg f) (pair x t))) := .equation (.proj 0 ys)
  have formula := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  exact Orient.equalYes ((firstEq formula).eqTrans (headEq _ _)) (numeralEquation ys 8)

end Annotation

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
