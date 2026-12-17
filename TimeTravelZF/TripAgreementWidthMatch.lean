import TimeTravelZF.TripAgreementWidthComparison

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match.Width
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


open TreeScan.Travel.Agreement
def result (s t : Program 2) (z : Params (Term n)) (a : Term n) :=
  WidthScan.run WidthScan.rule
    (lowered (Compare.entry (z.lhs s t a) (z.rhs s t a) z.r (Compare.key z.x z.y z.m))) z.d

def goal (s t : Program 2) (z : Params (Term n)) (a : Term n) :=
  Formula.eq (result s t z a) .one

def resultP (s t : Program 2) (p : Params (Program 1)) (a : Program 1) :=
  let ab := pairCode.apply₂ (lhsP s t p a) (rhsP s t p a)
  let key := pairCode.apply₂ ab p.r
  let env := pairCode.apply₂ (pairCode.apply₂ p.x p.y) p.m
  let x := lowerCode.apply₁ ((paramCourse Compare.step).apply₂ key env)
  (course (WidthScan.step WidthScan.rule)).apply₁
    (pairCode.apply₂ x (add.apply₂ x (add.apply₂ x p.d)))

def guard (s t : Program 2) (z : Params (Term n)) (a : Term n) :=
  Term.binary .add (Match.guard s t z a)
    (.binary .add (.binary .sub (.unary .succ z.i) z.d) (.binary .sub (.unary .succ z.j) z.d))

def guardP (s t : Program 2) (p : Params (Program 1)) (a : Program 1) :=
  let off := sub.apply₂ p.m p.r
  let gap := fun x => sub.apply₂ (succ.apply₁ (add.apply₂ x off)) p.d
  add.apply₂ (Match.guardP s t p a) (add.apply₂ (gap p.x) (gap p.y))

def test (s t : Program 2) :=
  ifZero.apply₃ (guardP s t readP src) (resultP s t readP src) (constNat 1 1)


def next (s t : Program 2) :=
  let tag := tailP.apply₁ src
  let l := leftCode.apply₁ body
  let r := rightCode.apply₁ body
  ifLt tag (constNat 1 3) (packP body (turnP readP))
    (ifLt tag (constNat 1 4)
      (ifOne (resultP s t readP l) (packP r readP) (packP l readP))
      (packP body (downP readP)))

def descent (s t : Program 2) : Descent := ⟨test s t,.leftCode,next s t⟩

variable {s t : Program 2} {z : Params (Term n)} {a b l r : Term n}
variable {xs : Fin 1 → Term n} {p : Params (Program 1)} {u : Program 1}

def resultEq (s t : Program 2) (h : Reads Δ xs p z)
    (e : Proof Δ (.eq (.app u xs) a)) :
    Proof Δ (.eq (.app (resultP s t p u) xs) (result s t z a)) := by
  have lr := renamed s t h e
  have ab := binaryComp .pairCode _ _ xs lr.1 lr.2
  have key := binaryComp .pairCode _ _ xs ab h.r
  have env := binaryComp .pairCode _ _ xs (binaryComp .pairCode _ _ xs h.x h.y) h.m
  have x := unaryComp lowerCode _ xs (binaryComp (paramCourse Compare.step) _ _ xs key env)
  exact unaryComp (course (WidthScan.step WidthScan.rule)) _ xs
    (binaryComp .pairCode _ _ xs x (binaryComp .add _ _ xs x (binaryComp .add _ _ xs x h.d)))

def guardEq (s t : Program 2) (h : Reads Δ xs p z) (e : Proof Δ (.eq (.app u xs) a)) :
    Proof Δ (.eq (.app (guardP s t p u) xs) (guard s t z a)) := by
  have off := binaryComp .sub _ _ xs h.m h.r
  have l := unaryComp .succ _ xs (binaryComp .add _ _ xs h.x off)
  have r := unaryComp .succ _ xs (binaryComp .add _ _ xs h.y off)
  exact binaryComp .add _ _ xs (Match.guardEq s t h e)
    (binaryComp .add _ _ xs (binaryComp .sub _ _ xs l h.d) (binaryComp .sub _ _ xs r h.d))

structure Data (Δ : List (Formula n)) (s t : Program 2) (z : Params (Term n)) (a : Term n)
    extends Info Δ s t z a where
  first : Proof Δ (Internal.lower z.d (.unary .succ z.i))
  second : Proof Δ (Internal.lower z.d (.unary .succ z.j))

def guardIntro (h : Data Δ s t z a) : Proof Δ (.eq (guard s t z a) .zero) :=
  addZeros (Match.guardIntro h.toInfo) (addZeros (boundZero h.first) (boundZero h.second))

def guardElim (h : Proof Δ (.eq (guard s t z a) .zero)) : Data Δ s t z a := by
  have e := splitZeros h
  have p := splitZeros (Proof.conjRight e)
  exact ⟨Match.guardElim (.conjLeft e),withinFromSub (.conjLeft p),withinFromSub (.conjRight p)⟩

def weaken (h : Data Δ s t z a) (P : Formula n) : Data (P :: Δ) s t z a :=
  guardElim (PRA.under P (guardIntro h))

def openTest (s t : Program 2) (z : Params (Term n)) (a : Term n) :
    Proof Δ (.eq (.unary (test s t) (pack a z))
      (.ternary .ifZero (guard s t z a) (result s t z a) .one)) := by
  have h := fields (Δ := Δ) a z
  exact ternaryComp .ifZero _ _ _ (args a z) (guardEq s t h.2 h.1)
    (resultEq s t h.2 h.1) (oneEq _)

structure Failure (Δ : List (Formula n)) (s t : Program 2)
    (z : Params (Term n)) (a : Term n) where
  info : Data Δ s t z a
  lost : Proof Δ (goal s t z a).neg

def pass (h : Data Δ s t z a) :
    Proof Δ (.eq (.unary (test s t) (pack a z)) (result s t z a)) :=
  (openTest s t z a).eqTrans
    ((mapThree .ifZero (guardIntro h) (.refl _) (.refl .one)).eqTrans (zeroBranch _ _))

def failure (h : Proof Δ ((descent s t).good (pack a z)).neg) :
    Failure Δ s t z a := by
  have bad : Proof Δ (Formula.eq (.ternary .ifZero (guard s t z a) (result s t z a) .one) .one).neg :=
    .impIntro (.impElim (PRA.under _ h) ((openTest s t z a).eqTrans assumeEq))
  have info := guardElim (Lift.forceLeft bad)
  exact ⟨info,.impIntro (.impElim (PRA.under _ h) ((PRA.under _ (pass info)).eqTrans assumeEq))⟩

def success (h : Data Δ s t z a) (ok : Proof Δ ((descent s t).good (pack a z))) :
    Proof Δ (goal s t z a) := (pass h).symmEq.eqTrans ok

end TreeScan.Match.Width
end TimeTravelZF.Aux.Replay.Numeric.Internal
