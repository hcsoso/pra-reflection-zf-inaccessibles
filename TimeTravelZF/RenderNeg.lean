import TimeTravelZF.MemberTransport

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Lowering Script.Scan

def numeralSum (i : Nat) : (j : Nat) → Proof Δ
    (.eq (.binary .add (.numeral i) (.numeral j)) (.numeral (i+j)))
  | 0 => addZero _
  | j+1 => (addSucc _ _).eqTrans (mapOne .succ (numeralSum i j))

def translateStep (e m : Program 1) : Program 2 :=
  let i : Program 2 := .proj 0
  let t := tagP i
  let p := bodyP i
  let get := fun a => readTable.apply₃ i (.proj 1) a
  ifLt t (constNat 2 1) (e.apply₁ p)
    (ifLt t (constNat 2 2) (m.apply₁ p)
      (nodeCode.apply₂ t (ifLt t (constNat 2 3) (get p)
        (ifLt t (constNat 2 4)
          (pairCode.apply₂ (get (leftCode.apply₁ p)) (get (rightCode.apply₁ p))) (get p)))))

def embedStep : Program 2 :=
  let i : Program 2 := .proj 0
  let t := tagP i
  let p := bodyP i
  let get := fun v => readTable.apply₃ i (.proj 1) v
  ifLt t (constNat 2 2) i
    (nodeCode.apply₂ (add.apply₂ t (constNat 2 6))
      (ifLt t (constNat 2 3) (get p)
        (ifLt t (constNat 2 4)
          (pairCode.apply₂ (get (leftCode.apply₁ p)) (get (rightCode.apply₁ p))) (get p))))

def negSubterm (f : Program 2) (a : Term n) :
    let i := negCode a
    let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table f) i) Fin.elim0)
    Proof Δ (.eq (.app (readTable.apply₃ (.proj 0) (.proj 1) (bodyP (.proj 0))) xs)
      (.unary (course f) a)) := by
  intro i xs
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have body := (moreEq hi).eqTrans (tailEq _ _)
  exact (ternaryComp .readTable _ (.proj 1) _ xs hi (.equation (.proj 1 xs)) body).eqTrans
    (Unary.readBody f _ _)

def negBody {k : Nat} (xs : Fin k → Term n) {p b : Program k} (c : Program k)
    {v : Term n} (tag : Proof Δ (.eq (.app p xs) (.numeral 2)))
    (yes : Proof Δ (.eq (.app b xs) v)) :
    Proof Δ (.eq (.app (ifLt p (constNat k 3) b c) xs) v) := by
  have hi := (binaryComp .sub _ _ xs (numeralEquation xs 3) tag).eqTrans
    ((mapTwo .sub (numeralSum 2 1).symmEq (.refl _)).eqTrans (cancelFirst _ _))
  exact takeSucc _ _ _ xs (i := .zero) hi yes

def translateNeg (e m : Program 1) (a : Term n) :
    Proof Δ (.eq (.unary (Source.translateWith e m) (negCode a))
      (negCode (.unary (Source.translateWith e m) a))) := by
  let i := negCode a
  let f := translateStep e m
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table f) i) Fin.elim0)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have tag := (firstEq hi).eqTrans (headEq (.numeral 2) a)
  have z := (binaryComp .sub _ _ xs (numeralEquation xs 1) tag).eqTrans
    ((mapTwo .sub (.refl _) (numeralSum 1 1).symmEq).eqTrans (subBound _ _))
  have eq := (binaryComp .sub _ _ xs (numeralEquation xs 2) tag).eqTrans (diffSelf _)
  refine (Unary.courseEq f i).eqTrans ?_
  unfold f translateStep
  exact takeZero _ _ _ xs z (takeZero _ _ _ xs eq (binaryComp .nodeCode _ _ xs tag
    (negBody xs _ tag (negSubterm f a))))

def embedNeg (a : Term n) :
    Proof Δ (.eq (.unary TriggerKeys.embedCode (negCode a))
      (tagTerm 8 (.unary TriggerKeys.embedCode a))) := by
  let i := negCode a
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table embedStep) i) Fin.elim0)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have tag := (firstEq hi).eqTrans (headEq (.numeral 2) a)
  have eq := (binaryComp .sub _ _ xs (numeralEquation xs 2) tag).eqTrans (diffSelf _)
  have out := (binaryComp .add _ _ xs tag (numeralEquation xs 6)).eqTrans (numeralSum 2 6)
  refine (Unary.courseEq embedStep i).eqTrans ?_
  unfold embedStep
  exact takeZero _ _ _ xs eq (binaryComp .nodeCode _ _ xs out
    (negBody xs _ tag (negSubterm embedStep a)))

open ZF.Bisimulation

def renderOpen (a : Term n) : Proof Δ (.eq (rendered a)
    (.unary TriggerKeys.embedCode (.unary (Source.translate templates) a))) :=
  unaryComp TriggerKeys.embedCode (Source.translate templates) (Fin.cases a Fin.elim0) (.refl _)

def renderNeg (a : Term n) : Proof Δ (.eq (rendered (negCode a)) (tagTerm 8 (rendered a))) := by
  have h : Proof Δ (.eq (.unary (Source.translate templates) (negCode a))
      (negCode (.unary (Source.translate templates) a))) :=
    translateNeg (Source.atomP templates.equality) (Source.atomP templates.membership) a
  exact (renderOpen _).eqTrans ((mapOne TriggerKeys.embedCode h).eqTrans
    ((embedNeg _).eqTrans (mapTwo .nodeCode (.refl _) (renderOpen a).symmEq)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
