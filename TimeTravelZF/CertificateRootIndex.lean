import TimeTravelZF.CertificateEquationDischarge

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Root
open Program PRLogic PRA Scan Scan.MP Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open RootCode (arguments advance root)
variable {n : Nat} {Δ : List (Formula n)} {x y i w d a b t : Term n}

def cancel (h : Proof Δ (lower x y)) :
    Proof Δ (.eq (.binary .sub y x) .zero) :=
  (mapTwo .sub (.refl y) h.symmEq).eqTrans (subBound _ _)

def increase (h : Proof Δ (lower x y)) :
    Proof Δ (.eq (.binary .sub (.unary .succ x) y) (.unary .succ (.binary .sub x y))) := by
  have e := (mapOne .succ h.symmEq).eqTrans (addSucc _ _).symmEq
  exact (mapTwo .sub e (.refl _)).eqTrans (cancelFirst _ _)

def slot (x : Term n) := cons .zero x

def shift (h : Proof Δ (lower x d)) :
    Proof Δ (.eq (Action.term .shift d (slot x)) (slot (.unary .succ x))) := by
  let xs := frame ordinary (slot x) d
  have u := source (Δ := Δ) ordinary (slot x) d
  have p := MP.right u
  have q := depth (Δ := Δ) ordinary (slot x) d
  have e := (binaryComp .sub _ _ xs q p).eqTrans (cancel h)
  refine (shiftOpen _ _).eqTrans (takeZero _ Shift.variableP _ xs (MP.left u) ?_)
  exact pairAt (.equation (.zero xs)) (takeZero _ _ _ xs e (unaryComp .succ _ xs p))

def subst (t : Term n) (h : Proof Δ (lower x d)) :
    Proof Δ (.eq (Action.term (.inst t) d (slot (.unary .succ x))) (slot x)) := by
  let z := slot (.unary .succ x)
  let xs := triple Substitution.step z d t
  have u := source (Δ := Δ) (parameter t) z d
  have p := lift (MP.right u)
  have q := lift (depth (Δ := Δ) (parameter t) z d)
  have e := (binaryComp .sub _ _ xs q p).eqTrans (cancel (withinNext h))
  have f := (binaryComp .sub _ _ xs p q).eqTrans (increase h)
  refine (substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs (lift (MP.left u)) ?_)
  exact takeZero _ _ _ xs e (takeSucc _ _ _ xs f
    (pairAt (.equation (.zero xs)) ((unaryComp .pred _ xs p).eqTrans (predSucc _))))

def before (h : Proof Δ (lower w (.binary .add (.unary .succ i) d))) :
    Proof Δ (lower w (.binary .add i d)) :=
  withinPrev (TreeScan.replaceBound (.refl w) (succAdd i d) h)

def enough (h : Proof Δ (lower w (.binary .add i d))) : Proof Δ (lower w i) :=
  TreeScan.extendBound h (withinOf (.refl _))

def gap (h : Proof Δ (lower w (.binary .add i d))) :
    Proof Δ (lower (.binary .sub w i) d) := by
  let j := Term.binary .sub w (.binary .add i d)
  have e := (mapTwo .sub (h.symmEq.eqTrans (addAssoc i d j)) (.refl i)).eqTrans
    (cancelFirst i (.binary .add d j))
  exact withinOf e.symmEq

def move (r : Action n) (d : Term n) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (r.vector d x) (r.vector d y)) := by
  match r with
  | .shift => exact mapOne .rightCode (mapTwo (Indexed.scan Shift.step) h (.refl d))
  | .inst t => exact mapOne .rightCode (mapThree (Substitution.scanWith Substitution.step) h (.refl d) (.refl t))

def empty (r : Action n) (d x y : Term n) :
    Proof Δ (.eq (r.vector d (.binary arguments .zero x)) (.binary arguments .zero y)) := by
  have v (w : Term n) : Proof Δ (.eq (.binary arguments .zero w) .zero) := by
    let xs : Fin 1 → Term n := Fin.cases w Fin.elim0
    exact (recBase w (.zero 1) RootCode.step).eqTrans (.equation (.zero xs))
  exact (move r d (v x)).eqTrans ((r.empty d).eqTrans (v y).symmEq)

end TimeTravelZF.Arithmetic.Certificate.Template.Root
