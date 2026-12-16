import TimeTravelZF.FusionSync

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Fusion
open Script.Scan ZF.Bisimulation Rename
open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n}

def liftedP (s : Scheme) (p : Program 1) :=
  (paramCourse (Renaming.step s.first)).apply₂ (pairCode.apply₂ p remS) envS

def liftedEq (s : Scheme) {xs : Fin 1 → Term n} {p : Program 1}
    (h : Commute.Fields Δ xs a r k t w d) (e : Proof Δ (.eq (.app p xs) b)) :
    Proof Δ (.eq (.app (liftedP s p) xs) (inner s b r k)) :=
  binaryComp (paramCourse (Renaming.step s.first)) _ _ xs
    (binaryComp .pairCode _ _ xs e h.rs) h.es

def guard (s : Scheme) (a r k t w : Term n) :=
  Term.binary .add
    (.binary .add (.binary .sub a r) (.binary .sub r (.unary .leftCode k)))
    (.binary .add
      (.binary .add (.binary .sub (inner s a r k) t) (.binary .sub t (.unary .leftCode w)))
      (.binary .add (delta (depth w t) (.binary .add (depth k r) (.numeral s.offset)))
        (.binary .add (.unary .rightCode k) (delta (.unary .rightCode w) (.numeral s.arg)))))

def guardP (s : Scheme) : Program 1 :=
  let l := leftCode.apply₁ envS
  let m := leftCode.apply₁ envT
  add.apply₂ (add.apply₂ (sub.apply₂ Lift.formulaP remS) (sub.apply₂ remS l))
    (add.apply₂ (add.apply₂ (sub.apply₂ (liftedP s Lift.formulaP) remT)
      (sub.apply₂ remT m))
      (add.apply₂ (deltaP (sub.apply₂ m remT) (add.apply₂ (sub.apply₂ l remS) (constNat 1 s.offset)))
        (add.apply₂ (rightCode.apply₁ envS) (deltaP (rightCode.apply₁ envT) (constNat 1 s.arg)))))

def guardEq (s : Scheme) {xs : Fin 1 → Term n} (h : Commute.Fields Δ xs a r k t w d) :
    Proof Δ (.eq (.app (guardP s) xs) (guard s a r k t w)) := by
  have l := unaryComp .leftCode _ xs h.es
  have m := unaryComp .leftCode _ xs h.et
  exact binaryComp .add _ _ xs
    (binaryComp .add _ _ xs (binaryComp .sub _ _ xs h.formula h.rs) (binaryComp .sub _ _ xs h.rs l))
    (binaryComp .add _ _ xs
      (binaryComp .add _ _ xs
        (binaryComp .sub _ _ xs (liftedEq s h h.formula) h.rt)
        (binaryComp .sub _ _ xs h.rt m))
      (binaryComp .add _ _ xs (deltaEq (binaryComp .sub _ _ xs m h.rt)
        (binaryComp .add _ _ xs (binaryComp .sub _ _ xs l h.rs) (numeralEquation xs s.offset)))
        (binaryComp .add _ _ xs (unaryComp .rightCode _ xs h.es)
          (deltaEq (unaryComp .rightCode _ xs h.et) (numeralEquation xs s.arg)))))

variable {s : Scheme}

def guardIntro (h : Sync Δ s a r k t w) : Proof Δ (.eq (guard s a r k t w) .zero) :=
  addZeros (addZeros (boundZero h.src.fits) (boundZero h.src.cap))
    (addZeros (addZeros (boundZero h.dst.fits) (boundZero h.dst.cap))
      (addZeros (deltaIntro h.level) (addZeros h.leftData (deltaIntro h.rightData))))

def guardElim (h : Proof Δ (.eq (guard s a r k t w) .zero)) : Sync Δ s a r k t w := by
  have u := splitZeros h
  have v := splitZeros (Proof.conjRight u)
  have l := splitZeros (Proof.conjLeft u)
  have m := splitZeros (Proof.conjLeft v)
  have i := splitZeros (Proof.conjRight v)
  have j := splitZeros (Proof.conjRight i)
  exact ⟨⟨withinFromSub (.conjLeft l),withinFromSub (.conjRight l)⟩,
    ⟨withinFromSub (.conjLeft m),withinFromSub (.conjRight m)⟩,
    deltaElim (.conjLeft i),.conjLeft j,deltaElim (.conjRight j)⟩

end TreeScan.Fusion

end TimeTravelZF.Aux.Replay.Numeric.Internal
