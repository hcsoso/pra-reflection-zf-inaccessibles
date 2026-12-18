import TimeTravelZF.BoundaryMarkerRead
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Journey
open Travel View
variable {z d u v w m r l : Term n} {xs : Fin 3 → Term n} {f q : Program 3}

def pane (u m : Term n) :=
  Target.body (raised (fst u)) (fst (snd u)) m (snd (snd u))

def paneEq (u m : Term n) : Proof Δ (View.same u (pane u m)) := by
  have e : Proof Δ (.eq (pair (fst u) (pair (fst (snd u)) (snd (snd u)))) u) :=
    (mapTwo .pairCode (.refl _) (PairRange.allPairs _)).eqTrans (PairRange.allPairs _)
  exact (mapTwo View.old e.symmEq (.refl _)).eqTrans (sameOf _ _ (.refl _) (.refl _))

def recoverPage (h : Proof Δ (View.same u v)) :
    Proof Δ (.eq v (pane u (marksOf v))) := by
  have e := h.symmEq.eqTrans (paneEq u (marksOf v))
  have a := (mapOne .rightCode (pairFields.right (Γ := Δ) (raised (fst u))
    (pair (fst (snd u)) (pair (marksOf v) (snd (snd u)))))).eqTrans (pairFields.right _ _)
  exact newInject e ((mapOne .leftCode a).eqTrans (pairFields.left _ _)).symmEq

def pageMarks (p i : Term n) := marksOf (Env.get p i)

def pageSlot (past : Proof Δ (View.pages a p)) (hit : Proof Δ (slot a i u)) :
    Proof Δ (slot p i (pane u (pageMarks p i))) := by
  have bound := replaceBound (pageLength past) (.refl _) (Grid.inside hit)
  have found := Inputs.available (g := p) (i := i) bound
  have old := mappedSlot View.old .zero hit
  have fresh := mappedSlot View.new .zero found
  have e := (Inputs.value old).symmEq.eqTrans
    ((mapTwo getDefault past (.refl i)).eqTrans (Inputs.value fresh))
  exact found.eqTrans (mapOne .succ (recoverPage (u := u) (v := Env.get p i) e))

def ordinary (d r i : Term n) :
    Proof Δ (.eq (.binary (Machine.ordinary 0) (pair d r) i) (.binary Lists.lookup d i)) := by
  let ys : Fin 2 → Term n := Fin.cases (pair d r) (Fin.cases i Fin.elim0)
  have b : Proof Δ (.eq (.app (.proj 0) ys) (pair d r)) := .equation (.proj 0 ys)
  have idx : Proof Δ (.eq (.app (.proj 1) ys) i) := .equation (.proj 1 ys)
  have z := numeralEquation (Δ := Δ) ys 0
  have test := (binaryComp .sub _ _ ys z idx).eqTrans (zeroSub i)
  have off := (binaryComp .sub _ _ ys idx z).eqTrans (subZero i)
  exact takeZero _ _ _ ys test (binaryComp Lists.lookup _ _ ys (Target.left b) off)

def liftedSlot (m : Term n) (hit : Proof Δ (slot (fst u) i a)) :
    Proof Δ (.eq (.binary (Machine.ordinary 0) (pane u m) i) (.unary .succ (lifted a))) :=
  (ordinary _ _ _).eqTrans ((mappedSlot liftDot .zero hit).eqTrans (mapOne .succ (liftAny _)))

def markList (u m : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.readMarks (pane u m)) m) := by
  let ys : Fin 1 → Term n := Fin.cases (pane u m) Fin.elim0
  have e : Proof Δ (.eq (.app .rightCode ys)
      (pair (fst (snd u)) (pair m (snd (snd u))))) := pairFields.right _ _
  exact Target.left (Target.right e)

def sameList (u m : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.same (pane u m)) (fst (fst (snd u)))) := by
  let ys : Fin 1 → Term n := Fin.cases (pane u m) Fin.elim0
  have e : Proof Δ (.eq (.app .rightCode ys)
      (pair (fst (snd u)) (pair m (snd (snd u))))) := pairFields.right _ _
  exact unaryComp .leftCode _ ys (Target.left e)
end Journey

end TimeTravelZF.Inaccessible.Deduction.Sequence
