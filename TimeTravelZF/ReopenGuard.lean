import TimeTravelZF.ReopenOffset

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Reopen
open Script.Scan ZF.Bisimulation Rename
open Commute (request remS remT envS envT delta deltaP deltaEq
  addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n}

def liftedP (p : Program 1) :=
  (paramCourse (Renaming.step liftIndex)).apply₂ (pairCode.apply₂ p remS) envS

def liftedEq {xs : Fin 1 → Term n} {p : Program 1}
    (h : Commute.Fields Δ xs a r k t w d) (e : Proof Δ (.eq (.app p xs) b)) :
    Proof Δ (.eq (.app (liftedP p) xs) (liftedBody b r k)) :=
  binaryComp (paramCourse (Renaming.step liftIndex)) _ _ xs
    (binaryComp .pairCode _ _ xs e h.rs) h.es

def guard (a r k t w : Term n) :=
  Term.binary .add
    (.binary .add (.binary .sub a r) (.binary .sub r (.unary .leftCode k)))
    (.binary .add
      (.binary .add (.binary .sub (liftedBody a r k) t) (.binary .sub t (.unary .leftCode w)))
      (.binary .add (delta (depth k r) (.unary .succ (depth w t)))
        (.unary .rightCode w)))

def guardP : Program 1 :=
  let l := leftCode.apply₁ envS
  let m := leftCode.apply₁ envT
  add.apply₂ (add.apply₂ (sub.apply₂ Lift.formulaP remS) (sub.apply₂ remS l))
    (add.apply₂ (add.apply₂ (sub.apply₂ (liftedP Lift.formulaP) remT)
      (sub.apply₂ remT m))
      (add.apply₂ (deltaP (sub.apply₂ l remS) (succ.apply₁ (sub.apply₂ m remT)))
        (rightCode.apply₁ envT)))

def guardEq {xs : Fin 1 → Term n} (h : Commute.Fields Δ xs a r k t w d) :
    Proof Δ (.eq (.app guardP xs) (guard a r k t w)) := by
  have l := unaryComp .leftCode _ xs h.es
  have m := unaryComp .leftCode _ xs h.et
  exact binaryComp .add _ _ xs
    (binaryComp .add _ _ xs (binaryComp .sub _ _ xs h.formula h.rs) (binaryComp .sub _ _ xs h.rs l))
    (binaryComp .add _ _ xs
      (binaryComp .add _ _ xs
        (binaryComp .sub _ _ xs (liftedEq h h.formula) h.rt)
        (binaryComp .sub _ _ xs h.rt m))
      (binaryComp .add _ _ xs (deltaEq (binaryComp .sub _ _ xs l h.rs) (unaryComp .succ _ xs (binaryComp .sub _ _ xs m h.rt)))
        (unaryComp .rightCode _ xs h.et)))

def guardIntro (h : Offset Δ a r k t w) : Proof Δ (.eq (guard a r k t w) .zero) :=
  addZeros (addZeros (boundZero h.src.fits) (boundZero h.src.cap))
    (addZeros (addZeros (boundZero h.dst.fits) (boundZero h.dst.cap))
      (addZeros (deltaIntro h.level) h.data))

def guardElim (h : Proof Δ (.eq (guard a r k t w) .zero)) : Offset Δ a r k t w := by
  have u := splitZeros h
  have v := splitZeros (Proof.conjRight u)
  have l := splitZeros (Proof.conjLeft u)
  have m := splitZeros (Proof.conjLeft v)
  have i := splitZeros (Proof.conjRight v)
  exact ⟨⟨withinFromSub (.conjLeft l),withinFromSub (.conjRight l)⟩,
    ⟨withinFromSub (.conjLeft m),withinFromSub (.conjRight m)⟩,
    deltaElim (.conjLeft i),.conjRight i⟩
end TreeScan.Reopen
end TimeTravelZF.Aux.Replay.Numeric.Internal
