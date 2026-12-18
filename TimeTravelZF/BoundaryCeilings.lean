import TimeTravelZF.BoundaryRoofRead
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}
namespace View
open Script.Scan TreeScan Target
open Source (cell)
variable {d r x y j g k m c u v : Term n}

namespace Insert
open Travel.Grid Travel.Birth

def filterLaw : Travel.Law where
  claim l d w :=
    .eq (chosen (Machine.topTest 0) l (argNew d (Travel.fst w) (Travel.snd w)))
        (chosen above l (argOld d (Travel.fst w) (Travel.snd w)))
  free _ _ _ := .eq _ _
  subst := by
    intros
    simp only [chosen,argNew,argOld,raised,Travel.mapped,pair,Travel.fst,Travel.snd,
      Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def filterRules : filterLaw.Rules where
  nil d w := (emptyFilter _ _).eqTrans (emptyFilter _ _).symmEq
  cons := by
    intro k Γ i l d w ih
    let P := passes above i (argOld d (Travel.fst w) (Travel.snd w))
    have e := topEq (Δ := Γ) d (Travel.fst w) (Travel.snd w) i
    refine Orient.split P ?_ ?_
    · have yes : Proof (P :: Γ) P := assumeEq
      exact (Travel.Grid.take ((PRA.under P e).eqTrans yes) l).eqTrans
        ((mapTwo .nodeCode (.refl _) (PRA.under P ih)).eqTrans (Travel.Grid.take yes l).symmEq)
    · have no : Proof (P.neg :: Γ) P.neg := .logical (.premise .zero)
      exact (Travel.Grid.skip (appNe (PRA.under _ e) no) l).eqTrans
        ((PRA.under _ ih).eqTrans (Travel.Grid.skip no l).symmEq)

def filters (l d r x : Term n) :
    Proof Δ (.eq (chosen (Machine.topTest 0) l (argNew d r x)) (chosen above l (argOld d r x))) := by
  have e := filterLaw.prove (Δ := Δ) filterRules l d (pair r x)
  have a := pairFields.left (Γ := Δ) r x
  have b := pairFields.right (Γ := Δ) r x
  have lhs := mapTwo .pairCode (mapTwo .pairCode (.refl (raised d)) a) b
  have rhs := mapTwo .pairCode (.refl d)
    (mapTwo .pairCode (mapOne .rightCode (mapOne .leftCode a)) b)
  exact (mapTwo (Lists.selectBy (Machine.topTest 0)) (.refl l) lhs.symmEq).eqTrans
    (e.eqTrans (mapTwo (Lists.selectBy above) (.refl _) rhs))

def width (d r : Term n) :
    Proof Δ (.eq (.unary (Machine.width 0) (pair (raised d) r)) (.unary Lists.size d)) :=
  (widthEq _ _).eqTrans (mappedSize _ _ _)

def ceilingEq (d r x : Term n) :
    Proof Δ (.eq (.binary (Machine.tops 0) (pair (raised d) r) x)
      (.ternary ceilings d (Travel.snd (Travel.fst r)) x)) := by
  let xs : Fin 2 → Term n := Fin.cases (pair (raised d) r) (Fin.cases x Fin.elim0)
  let ys : Fin 3 → Term n := Fin.cases d (Fin.cases (Travel.snd (Travel.fst r)) (Fin.cases x Fin.elim0))
  have w := (unaryComp (Δ := Δ) (Machine.width 0) (.proj 0) xs (.equation (.proj 0 xs))).eqTrans
    (width d r)
  have a := binaryComp (Lists.selectBy (Machine.topTest 0)) _ .pairCode xs
    (unaryComp Lists.indices _ xs w) (.refl _)
  have u : Proof Δ (.eq (.app (.proj 0) ys) d) := .equation (.proj 0 ys)
  have b := binaryComp (Lists.selectBy above) _ _ ys
    (unaryComp Lists.indices _ ys (unaryComp Lists.size _ ys u))
    (binaryComp .pairCode _ _ ys u (binaryComp .pairCode (.proj 1) (.proj 2) ys
      (.equation (.proj 1 ys)) (.equation (.proj 2 ys))))
  exact a.eqTrans ((filters _ d r x).eqTrans b.symmEq)

def added (d g x : Term n) :=
  Term.ternary Diagram.birthEdges d g (.unary .succ x)

def oldEdges (d g x : Term n) :
    Proof Δ (.eq (added d g x) (cell (pair x (.unary Lists.size d))
      (.binary Diagram.fromSlot (.ternary ceilings d g x) (.unary Lists.size d)))) := by
  let xs : Fin 3 → Term n := Fin.cases d (Fin.cases g (Fin.cases (.unary .succ x) Fin.elim0))
  have u : Proof Δ (.eq (.app (.proj 0) xs) d) := .equation (.proj 0 xs)
  have v : Proof Δ (.eq (.app (.proj 2) xs) (.unary .succ x)) := .equation (.proj 2 xs)
  have len := unaryComp Lists.size _ xs u
  have base := (unaryComp .pred _ xs v).eqTrans (predSucc x)
  exact takeSucc _ _ _ xs v (binaryComp .nodeCode _ _ xs (binaryComp .pairCode _ _ xs base len)
    (binaryComp Diagram.fromSlot _ _ xs (ternaryComp ceilings _ (.proj 1) _ xs u
      (.equation (.proj 1 xs)) base) len))

def edgeEq (d g k x : Term n) :
    Proof Δ (.eq (.binary (Machine.insertEdges 0) (pair (raised d) (pair g k)) x)
      (added d (Travel.snd g) x)) := by
  let r := pair g k
  let xs : Fin 2 → Term n := Fin.cases (pair (raised d) r) (Fin.cases x Fin.elim0)
  have w := (unaryComp (Δ := Δ) (Machine.width 0) (.proj 0) xs (.equation (.proj 0 xs))).eqTrans
    (width d r)
  have ce := (ceilingEq (Δ := Δ) d r x).eqTrans
    (mapThree ceilings (.refl _) (mapOne .rightCode (pairFields.left _ _)) (.refl _))
  exact (binaryComp .nodeCode _ _ xs (binaryComp .pairCode (.proj 1) _ xs (.equation (.proj 1 xs)) w)
    (binaryComp Machine.fromSlot (Machine.tops 0) _ xs ce w)).eqTrans (oldEdges _ _ _).symmEq
end Insert
end View

end TimeTravelZF.Inaccessible.Deduction
