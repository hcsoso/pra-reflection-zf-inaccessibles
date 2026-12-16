import TimeTravelZF.SeparateBound

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

open TriggerKeys (keepFirst)
open Transfer (atMap)
open Source.Skeleton (formP pureP dummy)

def shiftedTest (a : Term n) :=
  targetJoin (joinCode 1 .zero (.numeral 3)) (rendered (atMap (selectP 0 4) a))

def insertMatrix (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (.unary (TriggerKeys.matrix keepFirst) (predicate a)) (shiftedTest a)) := by
  let t := predicate a
  let ys : Fin 1 → Term n := Fin.cases t Fin.elim0
  have e := (binaryComp (Δ := Δ) (formulaRename keepFirst) (.proj 0) (.zero 1) ys
      (.equation (.proj 0 ys)) (.equation (.zero ys))).eqTrans (Rename.launch _ _ _)
  have l := (Rename.startAction (Δ := Δ) keepFirst t .zero .zero).eqTrans keepHead
  have r := (Rename.startAction (Δ := Δ) keepFirst t .zero (.numeral 2)).eqTrans (keepSucc .one)
  have mem := (Rename.atAtom keepFirst 1 (by decide) _ _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode l r))
  have parts := (Rename.atJoin keepFirst _ _ t (Rename.key t .zero) (withinSelf _)).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode mem (shiftedHole sc)))
  exact (unaryComp TriggerKeys.embedCode _ ys (e.eqTrans parts)).eqTrans
    ((embedJoin _ _).eqTrans (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (Rename.embedAtom 1 (by decide) _ _) (renderOpen _).symmEq)))

def testCode := ZF.Formula.conj (.mem 0 2) dummy
def payload (a : Term n) := Term.binary .pairCode .one (.binary .pairCode .zero (predicate a))

def rawMatrix (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.app (pureP seed 2 testCode) xs) (predicate a)) :=
  fixedEq 3 (binaryComp .pairCode _ _ xs (rawEq xs 0 2) (fill 0 2 sc e))

def joined {m : Nat} {ys : Fin m → Term n} {u v : Program m}
    (l : Proof Δ (.eq (.app u ys) x)) (r : Proof Δ (.eq (.app v ys) y)) :
    Proof Δ (.eq (.app (fixed 9 (pairCode.apply₂ u v)) ys) (targetJoin x y)) :=
  fixedEq 9 (binaryComp .pairCode _ _ ys l r)

def failuresAt (b : Term n) :=
  let m := joinCode 1 .zero .one
  targetJoin (tagTerm 8 (tagTerm 10 (targetJoin m (tagTerm 8 b))))
    (tagTerm 8 (tagTerm 10 (targetJoin (joinCode 2 .zero .one) (targetJoin b (tagTerm 8 m)))))

def request (b : Term n) := tagTerm 10 (targetJoin (joinCode 2 (.numeral 2) .zero)
  (targetJoin (joinCode 2 .zero .one) (failuresAt b)))

def failureEq {m : Nat} {ys : Fin m → Term n} {u : Program m}
    (e : Proof Δ (.eq (.app u ys) b)) :
    let z := constNat m 0
    let o := constNat m 1
    let mem := fixed 1 (pairCode.apply₂ z o)
    let pre := fixed 2 (pairCode.apply₂ z o)
    let join := fun x y : Program m => fixed 9 (pairCode.apply₂ x y)
    let deny := fun x : Program m => fixed 8 (fixed 10 x)
    Proof Δ (.eq (.app (join (deny (join mem (fixed 8 u)))
      (deny (join pre (join u (fixed 8 mem))))) ys) (failuresAt b)) := by
  have pair := binaryComp (Δ := Δ) .pairCode _ _ ys (numeralEquation ys 0) (numeralEquation ys 1)
  have mem := fixedEq 1 pair
  exact joined (fixedEq 8 (fixedEq 10 (joined mem (fixedEq 8 e))))
    (fixedEq 8 (fixedEq 10 (joined (fixedEq 2 pair) (joined e (fixedEq 8 mem)))))

def trigger (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (.unary TriggerKeys.insertKey (payload a)) (request (shiftedTest a))) := by
  let ys : Fin 1 → Term n := Fin.cases (payload a) Fin.elim0
  have i : Proof Δ (.eq (.app .leftCode ys) .one) := pairFields.left _ _
  have t : Proof Δ (.eq (.app .rightCode ys) (.binary .pairCode .zero (predicate a))) :=
    pairFields.right _ _
  have b := (unaryComp .leftCode _ ys t).eqTrans (pairFields.left _ _)
  have c := (unaryComp .rightCode _ ys t).eqTrans (pairFields.right _ _)
  have mat := (unaryComp (TriggerKeys.matrix keepFirst) _ ys c).eqTrans (insertMatrix sc)
  have z := numeralEquation (Δ := Δ) ys 0
  have o := numeralEquation (Δ := Δ) ys 1
  have l := (binaryComp .add _ _ ys i o).eqTrans (numeralSum 1 1)
  have r := (binaryComp .add _ _ ys b o).eqTrans (numeralSum 0 1)
  exact fixedEq 10 (joined (fixedEq 2 (binaryComp .pairCode _ _ ys l z))
    (joined (fixedEq 2 (binaryComp .pairCode _ _ ys z r)) (failureEq mat)))

def inserted (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.app (formP seed 1 (insertAt 1 0 testCode)) xs)
      (.unary TriggerKeys.insertKey (payload a))) := by
  have z := numeralEquation (Δ := Δ) xs 0
  have mat := joined (rawEq (Δ := Δ) xs 0 3) (filled 0 3 sc e)
  refine Proof.eqTrans ?_ (trigger sc).symmEq
  exact fixedEq 10 (joined (fixedEq 2 (binaryComp .pairCode _ _ xs (numeralEquation xs 2) z))
    (joined (fixedEq 2 (binaryComp .pairCode _ _ xs z (numeralEquation xs 1))) (failureEq mat)))

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
