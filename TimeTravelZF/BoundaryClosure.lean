import TimeTravelZF.BoundaryAutomatic
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

namespace Target
open Script.Scan TreeScan TreeScan.Travel.Inputs.Archive
variable {d r x y j : Term n}

open Travel.Grid

def nilRightLaw : Travel.Law where
  claim g _ _ := .eq (Travel.cat g .zero) g
  free _ _ _ := .eq _ _
  subst := by intros; simp only [Travel.cat,Formula.subst,Term.subst_binary,Term.subst_zero]

def nilRightRules : nilRightLaw.Rules where
  nil _ _ := Travel.catNil _
  cons x g _ _ ih := (Travel.catCons x g _).eqTrans (mapTwo .nodeCode (.refl _) ih)

def nilRight (x : Term n) : Proof Δ (.eq (Travel.cat x .zero) x) :=
  nilRightLaw.prove nilRightRules x .zero .zero

def appendSize (x y : Term n) :
    Proof Δ (.eq (.unary Lists.size (savedPage x y)) (.unary .succ (.unary Lists.size x))) :=
  (mapOne Lists.size (extendEq _ _).symmEq).eqTrans (Travel.Birth.length x y)

def closeEq (ok : Proof Δ (flat d)) (r g a : Term n) :
    Proof Δ (.eq (.ternary (Machine.closeGraph 0) (pair d r) g a)
      (sat (.unary Lists.size d) g a)) := by
  let xs : Fin 3 → Term n := Fin.cases (pair d r) (Fin.cases g (Fin.cases a Fin.elim0))
  have b : Proof Δ (.eq (.app (.proj 0) xs) (pair d r)) := .equation (.proj 0 xs)
  have width := (unaryComp (Machine.width 0) _ xs b).eqTrans (widthEq _ _)
  have extra := (unaryComp (Machine.automatic 0) _ xs b).eqTrans (noAuto ok r)
  have arrows := (binaryComp Lists.append (.proj 2) _ xs (.equation (.proj 2 xs)) extra).eqTrans
    (nilRight a)
  exact ternaryComp Diagram.saturate _ (.proj 1) _ xs width (.equation (.proj 1 xs)) arrows

def replace (d g r u : Term n) :
    Proof Δ (.eq (.binary Machine.replaceGraph (pair d (pair g r)) u) (pair d (pair u r))) := by
  let xs : Fin 2 → Term n := Fin.cases (pair d (pair g r)) (Fin.cases u Fin.elim0)
  have b : Proof Δ (.eq (.app (.proj 0) xs) (pair d (pair g r))) := .equation (.proj 0 xs)
  exact binaryComp .pairCode _ _ xs (left b)
    (binaryComp .pairCode (.proj 1) _ xs (.equation (.proj 1 xs)) (right (right b)))

def closeBoard (ok : Proof Δ (flat d)) (old r g a : Term n) :
    Proof Δ (.eq (.ternary (Machine.closeBoard 0) (pair d (pair old r)) g a)
      (pair d (pair (sat (.unary Lists.size d) g a) r))) := by
  let xs : Fin 3 → Term n := Fin.cases (pair d (pair old r)) (Fin.cases g (Fin.cases a Fin.elim0))
  exact (binaryComp Machine.replaceGraph (.proj 0) (Machine.closeGraph 0) xs
    (.equation (.proj 0 xs)) (closeEq ok _ _ _)).eqTrans (replace _ _ _ _)

def upper (ok : Proof Δ (flat d)) (r : Term n) :
    Proof Δ (.eq (.binary (Machine.upperEdges 0) (pair d r) .zero)
      (.binary Machine.toSlot (indices (.unary Lists.size d)) (.unary Lists.size d))) := by
  let xs : Fin 2 → Term n := Fin.cases (pair d r) (Fin.cases .zero Fin.elim0)
  exact binaryComp Machine.toSlot (Machine.region 0) _ xs (regionEq ok r)
    ((unaryComp (Machine.width 0) (.proj 0) xs (.equation (.proj 0 xs))).eqTrans (widthEq _ _))

def intoOp : Program 2 := pairCode.apply₂ (.proj 0) (.proj 1)

def intoLaw : Travel.Law where
  claim g i _ := .eq (.binary Diagram.intoSlot g i) (.binary Machine.toSlot g i)
  free _ _ _ := .eq _ _
  subst := by intros; simp only [Formula.subst,Term.subst_binary]

def intoRules : intoLaw.Rules where
  nil i _ := (Travel.mappedNil intoOp i).eqTrans (Travel.mappedNil .pairCode i).symmEq
  cons := by
    intro k Γ x g i v ih
    let xs : Fin 2 → Term k := Fin.cases x (Fin.cases i Fin.elim0)
    have e := binaryComp (Δ := Γ) .pairCode (.proj 0) (.proj 1) xs
      (.equation (.proj 0 xs)) (.equation (.proj 1 xs))
    exact (Travel.mappedCons intoOp x g i).eqTrans ((mapTwo .nodeCode e ih).eqTrans
      (Travel.mappedCons .pairCode x g i).symmEq)

def oldUpper (s a : Term n) :
    Proof Δ (.eq (.ternary Diagram.birthEdges s a .zero)
      (.binary Machine.toSlot (indices (.unary Lists.size s)) (.unary Lists.size s))) := by
  let xs : Fin 3 → Term n := Fin.cases s (Fin.cases a (Fin.cases .zero Fin.elim0))
  have len := unaryComp (Δ := Δ) Lists.size (.proj 0) xs (.equation (.proj 0 xs))
  exact takeZero (.proj 2) _ _ xs (.equation (.proj 2 xs))
    ((binaryComp Diagram.intoSlot _ _ xs (unaryComp Lists.indices _ xs len) len).eqTrans
      (intoLaw.prove intoRules _ _ .zero))

def upperMatch (ok : Proof Δ (flat d)) (r a : Term n)
    (len : Proof Δ (.eq (.unary Lists.size d) (.unary Lists.size s))) :
    Proof Δ (.eq (.binary (Machine.upperEdges 0) (pair d r) .zero)
      (.ternary Diagram.birthEdges s a .zero)) :=
  (upper ok r).eqTrans ((mapTwo Machine.toSlot (mapOne Lists.indices len) len).eqTrans
    (oldUpper _ _).symmEq)
end Target

end TimeTravelZF.Inaccessible.Deduction
