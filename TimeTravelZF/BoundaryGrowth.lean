import TimeTravelZF.BoundaryClosure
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

def body (d g m k : Term n) := pair d (pair g (pair m k))
def label (c f e : Term n) := pair c (pair .zero (pair f e))
def stamp (N p d f : Term n) := pair .zero
  (pair f (pair (.unary Lists.size p) (pair N (indices (.unary Lists.size d)))))

def fresh (N p d r c f e : Term n) :
    Proof Δ (.eq (.ternary (Machine.freshCode 0) N (pair p (pair d r)) (label c f e))
      (stamp N p d f)) := by
  let xs : Fin 3 → Term n := Fin.cases N
    (Fin.cases (pair p (pair d r)) (Fin.cases (label c f e) Fin.elim0))
  have st : Proof Δ (.eq (.app (.proj 1) xs) (pair p (pair d r))) := .equation (.proj 1 xs)
  have spec : Proof Δ (.eq (.app Machine.arg xs) (label c f e)) := .equation (.proj 2 xs)
  have len := (unaryComp (Machine.width 0) _ xs (right st)).eqTrans (widthEq d r)
  have credit := binaryComp .pairCode (.proj 0) _ xs (.equation (.proj 0 xs))
    (unaryComp Lists.indices _ xs len)
  have ticket := binaryComp .pairCode _ _ xs (unaryComp Lists.size _ xs (left st)) credit
  exact binaryComp .pairCode _ _ xs (left (right spec))
    (binaryComp .pairCode _ _ xs (left (right (right spec))) ticket)

def mark (d : Term n) :=
  let l := Term.unary Lists.size d
  Term.binary .nodeCode (pair (.unary .pred l) l) .zero

def Marked (c f z d : Term n) (Δ : List (Formula n)) :=
  (Proof Δ (.eq c .one) × Proof Δ (.eq f .one) × Proof Δ (.eq (mark d) z)) ⊕
  ((Proof Δ (Formula.eq c .one).neg ⊕ Proof Δ (Formula.eq f .one).neg) × Proof Δ (.eq .zero z))

def appNe {u v : Term n} (e : Proof Δ (.eq u v)) (ne : Proof Δ (Formula.eq v .one).neg) :
    Proof Δ (Formula.eq u .one).neg :=
  .impIntro (.impElim (PRA.under _ ne) ((PRA.under _ e.symmEq).eqTrans assumeEq))

def markEq (N p d r c f e z : Term n) (ok : Proof Δ (flat d)) (cond : Marked c f z d Δ) :
    Proof Δ (.eq (.ternary (Machine.markCode 0) N (pair p (pair d r)) (label c f e)) z) := by
  let xs : Fin 3 → Term n := Fin.cases N
    (Fin.cases (pair p (pair d r)) (Fin.cases (label c f e) Fin.elim0))
  have st : Proof Δ (.eq (.app (.proj 1) xs) (pair p (pair d r))) := .equation (.proj 1 xs)
  have spec : Proof Δ (.eq (.app Machine.arg xs) (label c f e)) := .equation (.proj 2 xs)
  have len := (unaryComp (Machine.width 0) _ xs (right st)).eqTrans (widthEq d r)
  have last := unaryComp .pred _ xs len
  have lvl := (binaryComp (Machine.level 0) _ _ xs (right st) last).eqTrans (levelEq ok r _)
  have same := Orient.equalYes lvl (left (right spec))
  have cont := left spec
  have roof := left (right (right spec))
  have nil := numeralEquation (Δ := Δ) xs 0
  cases cond with
  | inl yes =>
    have both : Proof Δ (.eq (.app (andP Machine.continued Machine.isRoof) xs) .one) :=
      Orient.selectYes (cont.eqTrans yes.1) (roof.eqTrans yes.2.1)
    have test : Proof Δ (.eq (.app (Machine.markTest 0) xs) .one) := Orient.selectYes both same
    exact Orient.selectYes test
      ((binaryComp .nodeCode _ _ xs (binaryComp .pairCode _ _ xs last len) nil).eqTrans yes.2.2)
  | inr no =>
    have bad : Proof Δ (Formula.eq (.app (andP Machine.continued Machine.isRoof) xs) .one).neg := by
      cases no.1 with
      | inl h => exact neOne (Orient.selectNo (appNe cont h) nil)
      | inr h =>
        refine Orient.split (.eq (.app Machine.continued xs) .one) ?_ ?_
        · exact appNe (Orient.selectYes assumeEq (PRA.under _ roof)) (PRA.under _ h)
        · exact neOne (Orient.selectNo (.logical (.premise .zero)) (PRA.under _ nil))
    have test : Proof Δ (.eq (.app (Machine.markTest 0) xs) .zero) := Orient.selectNo bad nil
    exact Orient.selectNo (neOne test) (nil.eqTrans no.2)

def grow (N p d g m k c f e z : Term n) (ok : Proof Δ (flat d)) (cond : Marked c f z d Δ) :
    Proof Δ (.eq (.ternary (Machine.enlargeCode 0) N (pair p (body d g m k)) (label c f e))
      (body (savedPage d (stamp N p d f)) g (Travel.cat m z) k)) := by
  let xs : Fin 3 → Term n := Fin.cases N
    (Fin.cases (pair p (body d g m k)) (Fin.cases (label c f e) Fin.elim0))
  have st : Proof Δ (.eq (.app (.proj 1) xs) (pair p (body d g m k))) := .equation (.proj 1 xs)
  have b := right st
  have ctrl := right (right b)
  have dots := binaryComp Lists.append _ _ xs (left b)
    (binaryComp .nodeCode (Machine.freshCode 0) _ xs (fresh _ _ _ _ _ _ _) (numeralEquation xs 0))
  have marks := binaryComp Lists.append _ (Machine.markCode 0) xs (left ctrl)
    (markEq _ _ _ _ _ _ _ _ ok cond)
  exact binaryComp .pairCode _ _ xs dots (binaryComp .pairCode _ _ xs (left (right b))
    (binaryComp .pairCode _ _ xs marks (right ctrl)))
end Target

end TimeTravelZF.Inaccessible.Deduction
