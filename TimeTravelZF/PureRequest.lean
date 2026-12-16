import TimeTravelZF.PureSync

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Pure
open Script.Scan ZF.Bisimulation

open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n} {s : Program 2}

def guard (a r k t w : Term n) :=
  Term.binary .add
    (.binary .add (.binary .sub a r) (.binary .sub r (.unary .leftCode k)))
    (.binary .add
      (.binary .add (.binary .sub (image a) t) (.binary .sub t (.unary .leftCode w)))
      (.binary .add (delta (Rename.depth k r) (Rename.depth w t))
        (delta (.unary .rightCode k) (.unary .rightCode w))))

def guardP : Program 1 :=
  let l := leftCode.apply₁ envS
  let m := leftCode.apply₁ envT
  add.apply₂ (add.apply₂ (sub.apply₂ Lift.formulaP remS) (sub.apply₂ remS l))
    (add.apply₂ (add.apply₂ (sub.apply₂ ((Source.translate templates).apply₁ Lift.formulaP) remT)
      (sub.apply₂ remT m))
      (add.apply₂ (deltaP (sub.apply₂ l remS) (sub.apply₂ m remT))
        (deltaP (rightCode.apply₁ envS) (rightCode.apply₁ envT))))

def guardEq {xs : Fin 1 → Term n} (h : Commute.Fields Δ xs a r k t w d) :
    Proof Δ (.eq (.app guardP xs) (guard a r k t w)) := by
  have l := unaryComp .leftCode _ xs h.es
  have m := unaryComp .leftCode _ xs h.et
  exact binaryComp .add _ _ xs
    (binaryComp .add _ _ xs (binaryComp .sub _ _ xs h.formula h.rs) (binaryComp .sub _ _ xs h.rs l))
    (binaryComp .add _ _ xs
      (binaryComp .add _ _ xs
        (binaryComp .sub _ _ xs (unaryComp (Source.translate templates) _ xs h.formula) h.rt)
        (binaryComp .sub _ _ xs h.rt m))
      (binaryComp .add _ _ xs (deltaEq (binaryComp .sub _ _ xs l h.rs) (binaryComp .sub _ _ xs m h.rt))
        (deltaEq (unaryComp .rightCode _ xs h.es) (unaryComp .rightCode _ xs h.et))))

def guardIntro (h : Sync Δ a r k t w) : Proof Δ (.eq (guard a r k t w) .zero) :=
  addZeros (addZeros (boundZero h.src.fits) (boundZero h.src.cap))
    (addZeros (addZeros (boundZero h.dst.fits) (boundZero h.dst.cap))
      (addZeros (deltaIntro h.level) (deltaIntro h.data)))

def guardElim (h : Proof Δ (.eq (guard a r k t w) .zero)) : Sync Δ a r k t w := by
  have u := splitZeros h
  have v := splitZeros (Proof.conjRight u)
  have l := splitZeros (Proof.conjLeft u)
  have m := splitZeros (Proof.conjLeft v)
  have i := splitZeros (Proof.conjRight v)
  exact ⟨⟨withinFromSub (.conjLeft l),withinFromSub (.conjRight l)⟩,
    ⟨withinFromSub (.conjLeft m),withinFromSub (.conjRight m)⟩,
    deltaElim (.conjLeft i),deltaElim (.conjRight i)⟩
end TreeScan.Pure
end TimeTravelZF.Aux.Replay.Numeric.Internal
