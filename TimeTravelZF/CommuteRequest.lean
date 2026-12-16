import TimeTravelZF.RenderSync

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Commute
open Script.Scan ZF.Bisimulation
open Rename (key Sync agrees depth)

variable {a b r k t w d x y : Term n} {s : Program 2}

def delta (x y : Term n) := Term.binary .add (.binary .sub x y) (.binary .sub y x)
def deltaP (x y : Program 1) := add.apply₂ (sub.apply₂ x y) (sub.apply₂ y x)

def deltaEq {xs : Fin 1 → Term n} {f g : Program 1}
    (h : Proof Δ (.eq (.app f xs) x)) (i : Proof Δ (.eq (.app g xs) y)) :
    Proof Δ (.eq (.app (deltaP f g) xs) (delta x y)) :=
  binaryComp .add _ _ xs (binaryComp .sub _ _ xs h i) (binaryComp .sub _ _ xs i h)

def addZeros (u : Proof Δ (.eq x .zero)) (v : Proof Δ (.eq y .zero)) :
    Proof Δ (.eq (.binary .add x y) .zero) :=
  (mapTwo .add u v).eqTrans (addZero _)

def splitZeros (z : Proof Δ (.eq (.binary .add x y) .zero)) :
    Proof Δ (.conj (.eq x .zero) (.eq y .zero)) :=
  .conjIntro ((cancelAdd _ _).symmEq.eqTrans ((mapTwo .sub z (.refl _)).eqTrans (zeroSub _)))
    ((cancelFirst _ _).symmEq.eqTrans ((mapTwo .sub z (.refl _)).eqTrans (zeroSub _)))

def deltaIntro (h : Proof Δ (.eq x y)) : Proof Δ (.eq (delta x y) .zero) :=
  addZeros ((mapTwo .sub h (.refl _)).eqTrans (diffSelf _))
    ((mapTwo .sub (.refl _) h).eqTrans (diffSelf _))

def deltaElim (z : Proof Δ (.eq (delta x y) .zero)) : Proof Δ (.eq x y) :=
  bothSubZero (.conjLeft (splitZeros z)) (.conjRight (splitZeros z))

def request (a r k t w d : Term n) := Lift.request a (Rename.key r t) (Rename.key k w) d
def args (a r k t w d : Term n) := Lift.args a (Rename.key r t) (Rename.key k w) d
def remS := leftCode.apply₁ Lift.remP
def remT := rightCode.apply₁ Lift.remP
def envS := leftCode.apply₁ Lift.envP
def envT := rightCode.apply₁ Lift.envP

structure Fields (Δ : List (Formula n)) (xs : Fin 1 → Term n) (a r k t w d : Term n)
    extends Lift.Fields Δ xs a (Rename.key r t) (Rename.key k w) d where
  rs : Proof Δ (.eq (.app remS xs) r)
  rt : Proof Δ (.eq (.app remT xs) t)
  es : Proof Δ (.eq (.app envS xs) k)
  et : Proof Δ (.eq (.app envT xs) w)

def fields (a r k t w d : Term n) : Fields Δ (args a r k t w d) a r k t w d := by
  have h := Lift.fields (Δ := Δ) a (Rename.key r t) (Rename.key k w) d
  exact ⟨h, (unaryComp .leftCode _ _ h.rem).eqTrans (pairFields.left _ _),
    (unaryComp .rightCode _ _ h.rem).eqTrans (pairFields.right _ _),
    (unaryComp .leftCode _ _ h.data).eqTrans (pairFields.left _ _),
    (unaryComp .rightCode _ _ h.data).eqTrans (pairFields.right _ _)⟩

def guard (a r k t w : Term n) :=
  Term.binary .add
    (.binary .add (.binary .sub a r) (.binary .sub r (.unary .leftCode k)))
    (.binary .add
      (.binary .add (.binary .sub (rendered a) t) (.binary .sub t (.unary .leftCode w)))
      (.binary .add (delta (depth k r) (depth w t))
        (delta (.unary .rightCode k) (.unary .rightCode w))))

def guardP : Program 1 :=
  let l := leftCode.apply₁ envS
  let m := leftCode.apply₁ envT
  add.apply₂ (add.apply₂ (sub.apply₂ Lift.formulaP remS) (sub.apply₂ remS l))
    (add.apply₂ (add.apply₂ (sub.apply₂ ((Source.render templates).apply₁ Lift.formulaP) remT)
      (sub.apply₂ remT m))
      (add.apply₂ (deltaP (sub.apply₂ l remS) (sub.apply₂ m remT))
        (deltaP (rightCode.apply₁ envS) (rightCode.apply₁ envT))))

def guardEq {xs : Fin 1 → Term n} (h : Fields Δ xs a r k t w d) :
    Proof Δ (.eq (.app guardP xs) (guard a r k t w)) := by
  have l := unaryComp .leftCode _ xs h.es
  have m := unaryComp .leftCode _ xs h.et
  exact binaryComp .add _ _ xs
    (binaryComp .add _ _ xs (binaryComp .sub _ _ xs h.formula h.rs) (binaryComp .sub _ _ xs h.rs l))
    (binaryComp .add _ _ xs
      (binaryComp .add _ _ xs
        (binaryComp .sub _ _ xs (unaryComp (Source.render templates) _ xs h.formula) h.rt)
        (binaryComp .sub _ _ xs h.rt m))
      (binaryComp .add _ _ xs (deltaEq (binaryComp .sub _ _ xs l h.rs) (binaryComp .sub _ _ xs m h.rt))
        (deltaEq (unaryComp .rightCode _ xs h.es) (unaryComp .rightCode _ xs h.et))))

def boundZero (h : Proof Δ (Internal.lower y x)) : Proof Δ (.eq (.binary .sub x y) .zero) :=
  (mapTwo .sub (.refl x) h.symmEq).eqTrans (subBound _ _)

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

end TreeScan.Commute
end TimeTravelZF.Aux.Replay.Numeric.Internal
