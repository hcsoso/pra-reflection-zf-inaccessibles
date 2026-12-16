import TimeTravelZF.SourceCut

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def memberStep : Program 3 :=
  let c : Program 3 := .proj 0
  let w : Program 3 := .proj 2
  let h := tailP.apply₁ c
  let later := readTable.apply₃ c (.proj 1) (headP.apply₁ c)
  ifZero.apply₃ c (.zero 3)
    (ifLt h w later (ifLt w h later (succ.apply₁ (.zero 3))))

def present (g a : Term n) := Formula.eq (.binary .contextMember g a) .one

def memberNil (a : Term n) : Proof Δ (.eq (.binary .contextMember .zero a) .zero) := by
  let xs := input .zero (.binary (paramTable memberStep) .zero a) a
  refine (courseEquation memberStep .zero a).eqTrans ?_
  unfold memberStep
  exact takeZero (.proj 0) (.zero 3) _ xs (.equation (.proj 0 xs)) (.equation (.zero xs))

def compareHead (h a b : Term n) :=
  Term.ternary .ifZero (.binary .sub a h)
    (.ternary .ifZero (.binary .sub h a) .one b) b

def memberCons (h g a : Term n) :
    Proof Δ (.eq (.binary .contextMember (push h g) a)
      (compareHead h a (.binary .contextMember g a))) := by
  let x := push h g
  let xs := input x (.binary (paramTable memberStep) x a) a
  have c : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have w : Proof Δ (.eq (.app (.proj 2) xs) a) := .equation (.proj 2 xs)
  have first := (unaryComp tailP _ xs c).eqTrans (pairFields.tailNode h g)
  have rest := (unaryComp headP _ xs c).eqTrans (pairFields.headNode h g)
  have later := (ternaryComp .readTable _ (.proj 1) _ xs c (.equation (.proj 1 xs)) rest).eqTrans
    (readTail memberStep h g a)
  refine (courseEquation memberStep x a).eqTrans ?_
  unfold memberStep
  exact takeSucc (.proj 0) (.zero 3) _ xs (c.eqTrans (nodeEq _ _))
    (ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs w first)
      (ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs first w) (oneEq xs) later) later)

def presentHead (h g : Term n) : Proof Δ (present (push h g) h) := by
  have eq := diffSelf (Δ := Δ) h
  exact (memberCons h g h).eqTrans ((mapThree .ifZero eq
    ((mapThree .ifZero eq (.refl .one) (.refl _)).eqTrans (zeroBranch _ _))
    (.refl _)).eqTrans (zeroBranch _ _))

def sameBranches (t a : Term n) : Proof Δ (.eq (.ternary .ifZero t a a) a) := by
  refine casesOf (P := .eq t .zero) (Q := .eq t (.unary .succ (.unary .pred t))) (zeroCases t) ?_ ?_
  · exact (mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _)
  · exact (mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def presentTail (h : Term n) {g a : Term n} (mem : Proof Δ (present g a)) :
    Proof Δ (present (push h g) a) :=
  (memberCons h g a).eqTrans ((mapThree .ifZero (.refl _)
    ((mapThree .ifZero (.refl _) (.refl .one) mem).eqTrans (sameBranches _ _)) mem).eqTrans
      (sameBranches _ _))

def forceZero {x y b : Term n} (ok : Proof Δ (.eq (.ternary .ifZero x y b) .one))
    (miss : Proof Δ (Formula.eq b .one).neg) : Proof Δ (.eq x .zero) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  have pos : Proof ((Formula.eq x .zero).neg :: Δ) (.eq x (.unary .succ (.unary .pred x))) :=
    .impElim (zeroCases _) (.logical (.premise .zero))
  exact .absurd (.impElim (PRA.under _ miss)
    (((mapThree .ifZero pos (.refl y) (.refl b)).eqTrans (succBranch _ _ _)).symmEq.eqTrans
      (PRA.under _ ok)))

def headOrTail {h a b : Term n} {R : Formula n}
    (ok : Proof Δ (.eq (compareHead h a b) .one))
    (eq : Proof Δ (.imp (.eq h a) R)) (later : Proof Δ (.imp (.eq b .one) R)) : Proof Δ R := by
  let P := Formula.eq b .one
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  refine casesOf (P := P) (Q := P.neg) split (.impElim (PRA.under _ later) assumeEq) ?_
  have miss : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
  have first := forceZero (x := .binary .sub a h) (y := .ternary .ifZero (.binary .sub h a) .one b)
    (PRA.under _ ok) miss
  have inner := ((mapThree .ifZero first (.refl (.ternary .ifZero (.binary .sub h a) .one b))
    (.refl b)).eqTrans (zeroBranch _ _)).symmEq.eqTrans (PRA.under _ ok)
  have second := forceZero inner miss
  exact .impElim (PRA.under _ eq) (bothSubZero second first)

def memberCases {h g a : Term n} {R : Formula n}
    (ok : Proof Δ (present (push h g) a))
    (eq : Proof Δ (.imp (.eq h a) R)) (later : Proof Δ (.imp (present g a) R)) : Proof Δ R :=
  headOrTail ((memberCons h g a).symmEq.eqTrans ok) eq later

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
