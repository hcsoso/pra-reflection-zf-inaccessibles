import TimeTravelZF.BoundaryTripRead
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Journey
open Travel View
variable {z d u v w m r l : Term n} {xs : Fin 3 → Term n} {f q : Program 3}

def gate (h : Proof Δ (.eq (.app (ifOne f q (.zero 3)) xs) .one)) :
    Proof Δ (.eq (.app f xs) .one) × Proof Δ (.eq (.app q xs) .one) := by
  have e : Proof Δ (.eq (.app f xs) .one) := by
    refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
    exact .impElim (.succNotZero .zero) ((PRA.under _ h.symmEq).eqTrans
      (Orient.selectNo (.logical (.premise .zero)) (.equation (.zero xs))))
  exact ⟨e,(Orient.selectYes (v := .zero 3) e (.refl _)).symmEq.eqTrans h⟩

def marker (h : Proof Δ (companion x a b)) :
    Proof Δ (.eq (fst b) .one) ×
    Proof Δ (.eq (.binary Lists.sameSet (history b) (Source.cell x (history a))) .one) := by
  let ys := input x a b
  have arg : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have key : Proof Δ (.eq (.app (.proj 1) ys) a) := .equation (.proj 1 ys)
  have mark : Proof Δ (.eq (.app (.proj 2) ys) b) := .equation (.proj 2 ys)
  have prev := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys key))
  have next := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys mark))
  have eq := binaryComp Lists.sameSet _ _ ys next (binaryComp .nodeCode _ _ ys arg prev)
  have parts := gate (xs := ys) h
  exact ⟨(unaryComp .leftCode _ ys mark).symmEq.eqTrans parts.1,eq.symmEq.eqTrans parts.2⟩

def inclusions (h : Proof Δ (.eq (.binary Lists.sameSet a b) .one)) :
    Proof Δ (Travel.sub a b) × Proof Δ (Travel.sub b a) := by
  let ys : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  let zs := input a b .zero
  let f := Lists.included.apply₂ (.proj 0 : Program 3) (.proj 1)
  let g := Lists.included.apply₂ (.proj 1 : Program 3) (.proj 0)
  have e := ternaryComp (Δ := Δ) (ifOne f g (.zero 3)) (.proj 0) (.proj 1) (.zero 2) ys
    (.equation (.proj 0 ys)) (.equation (.proj 1 ys)) (.equation (.zero ys))
  have parts := gate (xs := zs) (e.symmEq.eqTrans h)
  have A : Proof Δ (.eq (.app (.proj 0) zs) a) := .equation (.proj 0 zs)
  have B : Proof Δ (.eq (.app (.proj 1) zs) b) := .equation (.proj 1 zs)
  exact ⟨(binaryComp Lists.included _ _ zs A B).symmEq.eqTrans parts.1,
    (binaryComp Lists.included _ _ zs B A).symmEq.eqTrans parts.2⟩

def lifted (a : Term n) :=
  pair .zero (dot (fst a) (Travel.stamp a) (.unary .succ (credit a)) (history a))

def flagEq (a : Term n) : Proof Δ (.eq (.unary Machine.Trip.flag (lifted a)) (fst a)) := by
  let ys : Fin 1 → Term n := Fin.cases (lifted a) Fin.elim0
  exact (unaryComp .leftCode .rightCode ys (pairFields.right _ _)).eqTrans (pairFields.left _ _)

def ticketEq (a : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.tick (lifted a)) (Travel.stamp a)) := by
  let ys : Fin 1 → Term n := Fin.cases (lifted a) Fin.elim0
  have e : Proof Δ (.eq (.app .rightCode ys)
      (dot (fst a) (Travel.stamp a) (.unary .succ (credit a)) (history a))) := pairFields.right _ _
  exact Target.left (Target.right e)

def creditEq (a : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.credit (lifted a)) (.unary .succ (credit a))) := by
  let ys : Fin 1 → Term n := Fin.cases (lifted a) Fin.elim0
  have e : Proof Δ (.eq (.app .rightCode ys)
      (dot (fst a) (Travel.stamp a) (.unary .succ (credit a)) (history a))) := pairFields.right _ _
  exact Target.left (Target.right (Target.right e))

def historyEq (a : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.history (lifted a)) (history a)) := by
  let ys : Fin 1 → Term n := Fin.cases (lifted a) Fin.elim0
  have e : Proof Δ (.eq (.app .rightCode ys)
      (dot (fst a) (Travel.stamp a) (.unary .succ (credit a)) (history a))) := pairFields.right _ _
  exact Target.right (Target.right (Target.right e))
end Journey

end TimeTravelZF.Inaccessible.Deduction.Sequence
