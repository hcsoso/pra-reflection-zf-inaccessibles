import TimeTravelZF.BoundaryActions
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Script.Scan

inductive Action where
  | draw | descend | travel

def Action.tag (c : Action) : Term n :=
  match c with
  | .draw => .zero
  | .descend => .one
  | .travel => .unary .succ .one

def Action.pick (c : Action) (d r t : Program 3) : Program 3 :=
  match c with
  | .draw => d
  | .descend => r
  | .travel => t

def twiceNe : Proof Δ (Formula.eq (.unary .succ .one) .one).neg :=
  .impIntro (.impElim (.succNotZero .zero)
    (((predSucc .one).symmEq.eqTrans (mapOne .pred assumeEq)).eqTrans (predSucc .zero)))

def Action.dispatchAt {m : Nat} (c : Action) (k d r t z : Program m) (xs : Fin m → Term n)
    (tag : Proof Δ (.eq (.app k xs) c.tag)) {v : Term n}
    (hd : c = .draw → Proof Δ (.eq (.app d xs) v))
    (hr : c = .descend → Proof Δ (.eq (.app r xs) v))
    (ht : c = .travel → Proof Δ (.eq (.app t xs) v)) :
    Proof Δ (.eq (.app (ifZero.apply₃ k d (ifOne k r (ifOne (pred.apply₁ k) t z))) xs) v) := by
  cases c with
  | draw => exact takeZero _ _ _ xs tag (hd rfl)
  | descend => exact takeSucc _ _ _ xs (i := .zero) tag (TreeScan.Orient.selectYes tag (hr rfl))
  | travel =>
    have ne : Proof Δ (Formula.eq (.app k xs) .one).neg :=
      .impIntro (.impElim twiceNe ((PRA.under _ tag.symmEq).eqTrans assumeEq))
    exact takeSucc _ _ _ xs (i := .one) tag (TreeScan.Orient.selectNo ne
      (TreeScan.Orient.selectYes ((unaryComp .pred k xs tag).eqTrans (predSucc .one)) (ht rfl)))

def Action.step (c : Action) (d r t : Program 3) (N s a : Term n)
    (live : Proof Δ (nonzeroTerm s)) :
    Proof Δ (.eq (.ternary (Machine.choose d r t) (.binary .nodeCode c.tag a) s N)
      (Pairing.use (c.pick d r t) N s a)) := by
  let m := Term.binary .nodeCode c.tag a
  let xs : Fin 3 → Term n := Fin.cases m (Fin.cases s (Fin.cases N Fin.elim0))
  let i : Program 3 := .proj 0
  have hi : Proof Δ (.eq (.app i xs) (.unary .succ (.binary .pairCode c.tag a))) :=
    (Proof.equation (.proj 0 xs)).eqTrans (nodeEq _ _)
  have hs : Proof Δ (.eq (.app (.proj 1) xs) s) := .equation (.proj 1 xs)
  have raw := (unaryComp .pred i xs hi).eqTrans (predSucc _)
  have tag := (unaryComp .leftCode _ xs raw).eqTrans (pairFields.left _ _)
  have pay := (unaryComp .rightCode _ xs raw).eqTrans (pairFields.right _ _)
  have act := fun f : Program 3 => ternaryComp f Machine.arg _ _ xs
    (show Proof Δ (.eq (.app Machine.arg xs) N) from .equation (.proj 2 xs))
    (unaryComp .pred _ xs hs) pay
  unfold Machine.choose
  refine takeSucc _ _ _ xs (i := .unary .pred s) (hs.eqTrans (.impElim (zeroCases _) live))
    (takeSucc _ _ _ xs hi ?_)
  refine c.dispatchAt _ _ _ _ _ xs tag ?_ ?_ ?_
  · intro e; subst c; exact act d
  · intro e; subst c; exact act r
  · intro e; subst c; exact act t

def Action.blockStepEq (c : Action) (d r t : Program 3) (N s a b : Term n)
    {u : Term n} (tail : Proof Δ (.eq (block (Machine.choose d r t) N s b) u))
    (live : Proof Δ (nonzeroTerm u)) :
    Proof Δ (.eq (block (Machine.choose d r t) N s
      (.binary .nodeCode (.binary .nodeCode c.tag a) b))
      (Pairing.use (c.pick d r t) N u a)) :=
  (consBlock _ _ _ _ _).eqTrans ((mapThree _ (.refl _) tail (.refl _)).eqTrans
    (c.step d r t N u a live))

end TimeTravelZF.Inaccessible.Deduction
