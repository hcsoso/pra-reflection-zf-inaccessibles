import TimeTravelZF.CertificateWalkVariable

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Walk
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {x y z d v a b t : Term n} {f g : Program 2}

namespace Action

def formulaMode : Action n → Mode n
  | .shift => .plain Shift.formStep
  | .inst t => .param Substitution.formulaStep t

def form (r : Action n) (d x : Term n) := value r.formulaMode x d

def falsum (r : Action n) (d : Term n) :
    Proof Δ (.eq (r.form d bottom) bottom) := by
  have h := source (Δ := Δ) r.formulaMode bottom d
  match r with
  | .shift =>
    exact (unfoldAt Shift.formStep _ _).eqTrans (takeZero _ _ _ _ (MP.left h) h)
  | .inst t =>
    exact (paramOpen Substitution.formulaStep _ _ _).eqTrans
      (takeZero _ _ _ _ (lift (MP.left h)) (lift h))

def atom (r : Action n) (d x y : Term n) :
    Proof Δ (.eq (r.form d (equals x y)) (equals (r.term d x) (r.term d y))) := by
  let z := equals x y
  match r with
  | .shift =>
    let s := Shift.formStep
    let xs := frame (.plain s) z d
    have h := source (Δ := Δ) (.plain s) z d
    have w := depth (Δ := Δ) (.plain s) z d
    have l := (binaryComp Shift.expr _ _ xs (MP.left (MP.right h)) w).eqTrans (shiftTerm _ _)
    have u := (binaryComp Shift.expr _ _ xs (MP.right (MP.right h)) w).eqTrans (shiftTerm _ _)
    refine (unfoldAt s _ _).eqTrans (takeSucc _ _ _ xs (i := .zero) (MP.left h) ?_)
    exact lessYes (i := 1) (j := 2) (by decide) (MP.left h) (constantAt _ _)
      (pairAt (constantAt 1 xs) (pairAt l u))
  | .inst t =>
    let s := Substitution.formulaStep
    let xs := triple s z d t
    have h := source (Δ := Δ) (.param s t) z d
    have w := lift (depth (Δ := Δ) (.param s t) z d)
    have p : Proof Δ (.eq (.app (.proj 2) xs) t) := .equation (.proj 2 xs)
    have l := (ternaryComp Substitution.expr _ _ _ xs (lift (MP.left (MP.right h))) w p).eqTrans
      (substTerm _ _ _)
    have u := (ternaryComp Substitution.expr _ _ _ xs (lift (MP.right (MP.right h))) w p).eqTrans
      (substTerm _ _ _)
    refine (paramOpen s _ _ _).eqTrans (takeSucc _ _ _ xs (i := .zero) (lift (MP.left h)) ?_)
    exact lessYes (i := 1) (j := 2) (by decide) (lift (MP.left h)) (constantAt _ _)
      (pairAt (constantAt 1 xs) (pairAt l u))

def connective (r : Action n) (i : Nat) (lo : 2 ≤ i+1) (hi : i+1 < 4) (d x y : Term n) :
    Proof Δ (.eq (r.form d (cons (.numeral (i+1)) (cons x y)))
      (cons (.numeral (i+1)) (cons (r.form d x) (r.form d y)))) := by
  let z := cons (.numeral (i+1)) (cons x y)
  match r with
  | .shift =>
    let s := Shift.formStep
    have h := MP.left (source (Δ := Δ) (.plain s) z d)
    exact (unfoldAt s _ _).eqTrans (takeSucc _ _ _ _ (i := .numeral i) h
      (lessNo lo h (constantAt _ _) (lessYes hi h (constantAt _ _) (binary (.plain s) _ _ _ _))))
  | .inst t =>
    let s := Substitution.formulaStep
    have h := lift (MP.left (source (Δ := Δ) (.param s t) z d))
    exact (paramOpen s _ _ _).eqTrans (takeSucc _ _ _ _ (i := .numeral i) h
      (lessNo lo h (constantAt _ _) (lessYes hi h (constantAt _ _)
        (lift (binary (.param s t) _ _ _ _)))))

def binder (r : Action n) (i : Nat) (lo : 4 ≤ i+1) (d x : Term n) :
    Proof Δ (.eq (r.form d (cons (.numeral (i+1)) x))
      (cons (.numeral (i+1)) (r.form (.unary .succ d) x))) := by
  let z := cons (.numeral (i+1)) x
  have le : 2 ≤ i+1 := by omega
  match r with
  | .shift =>
    let s := Shift.formStep
    have h := MP.left (source (Δ := Δ) (.plain s) z d)
    exact (unfoldAt s _ _).eqTrans (takeSucc _ _ _ _ (i := .numeral i) h
      (lessNo le h (constantAt _ _) (lessNo lo h (constantAt _ _) (quant (.plain s) _ _ _))))
  | .inst t =>
    let s := Substitution.formulaStep
    have h := lift (MP.left (source (Δ := Δ) (.param s t) z d))
    exact (paramOpen s _ _ _).eqTrans (takeSucc _ _ _ _ (i := .numeral i) h
      (lessNo le h (constantAt _ _) (lessNo lo h (constantAt _ _)
        (lift (quant (.param s t) _ _ _)))))

def instanceEq (a t : Term n) :
    Proof Δ (.eq (instanceOf a t) (form (.inst t) .zero a)) := by
  let xs := slots a t
  exact ternaryComp (Substitution.scanWith Substitution.formulaStep) (.proj 0) (.zero 2) (.proj 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs)) (.equation (.proj 1 xs))

end Action
end TimeTravelZF.Arithmetic.Certificate.Walk
