import TimeTravelZF.MatchGuardCode

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


def result (q : Program 3) (s t : Program 2) (z : Params (Term n)) (a : Term n) :=
  Term.binary (checkAt q)
    (lowered (Compare.entry (z.lhs s t a) (z.rhs s t a) z.r (Compare.key z.x z.y z.m)))
    (Compare.triple z.i z.j (z.lhs s t a) (z.rhs s t a))

def resultP (q : Program 3) (s t : Program 2) (p : Params (Program 1)) (a : Program 1) :=
  let ab := pairCode.apply₂ (lhsP s t p a) (rhsP s t p a)
  let key := pairCode.apply₂ ab p.r
  let env := pairCode.apply₂ (pairCode.apply₂ p.x p.y) p.m
  let d := sub.apply₂ p.m p.r
  let xy := pairCode.apply₂ (add.apply₂ p.x d) (add.apply₂ p.y d)
  let ctx := Source.Matrix.ctxP.apply₂ (pairCode.apply₂ xy ab) (.zero 1)
  let entry := (paramCourse Compare.step).apply₂ key env
  (checkAt q).apply₂ (lowerCode.apply₁ entry) ctx

def test (q : Program 3) (s t : Program 2) :=
  ifZero.apply₃ (guardP s t readP src) (resultP q s t readP src) (constNat 1 1)

def body := headP.apply₁ src
def next (q : Program 3) (s t : Program 2) :=
  let tag := tailP.apply₁ src
  let l := leftCode.apply₁ body
  let r := rightCode.apply₁ body
  ifLt tag (constNat 1 3) (packP body (turnP readP))
    (ifLt tag (constNat 1 4)
      (ifOne (resultP q s t readP l) (packP r readP) (packP l readP))
      (packP body (downP readP)))

def descent (q : Program 3) (s t : Program 2) : Descent := ⟨test q s t,.leftCode,next q s t⟩

variable {s t : Program 2} {q : Program 3} {z : Params (Term n)} {a b l r : Term n}
variable {xs : Fin 1 → Term n} {p : Params (Program 1)} {u : Program 1}

def resultEq (q : Program 3) (s t : Program 2) (h : Reads Δ xs p z)
    (e : Proof Δ (.eq (.app u xs) a)) :
    Proof Δ (.eq (.app (resultP q s t p u) xs) (result q s t z a)) := by
  have lr := renamed s t h e
  have ab := binaryComp .pairCode _ _ xs lr.1 lr.2
  have key := binaryComp .pairCode _ _ xs ab h.r
  have env := binaryComp .pairCode _ _ xs (binaryComp .pairCode _ _ xs h.x h.y) h.m
  have level := binaryComp .sub _ _ xs h.m h.r
  have xy := binaryComp .pairCode _ _ xs (binaryComp .add _ _ xs h.x level)
    (binaryComp .add _ _ xs h.y level)
  have ctx := (binaryComp Source.Matrix.ctxP _ (.zero 1) xs
    (binaryComp .pairCode _ _ xs xy ab) (.equation (.zero xs))).eqTrans
      (Compare.contextEq z.i z.j (z.lhs s t a) (z.rhs s t a) .zero)
  exact binaryComp (checkAt q) _ _ xs
    (unaryComp lowerCode _ xs (binaryComp (paramCourse Compare.step) _ _ xs key env)) ctx

def openTest (q : Program 3) (s t : Program 2) (z : Params (Term n)) (a : Term n) :
    Proof Δ (.eq (.unary (test q s t) (pack a z))
      (.ternary .ifZero (guard s t z a) (result q s t z a) .one)) := by
  have h := fields (Δ := Δ) a z
  exact ternaryComp .ifZero _ _ _ (args a z) (guardEq s t h.2 h.1)
    (resultEq q s t h.2 h.1) (oneEq _)

structure Failure (Δ : List (Formula n)) (q : Program 3) (s t : Program 2)
    (z : Params (Term n)) (a : Term n) where
  info : Info Δ s t z a
  lost : Proof Δ (goal q s t z a).neg

def pass (h : Info Δ s t z a) (q : Program 3) :
    Proof Δ (.eq (.unary (test q s t) (pack a z)) (result q s t z a)) :=
  (openTest q s t z a).eqTrans
    ((mapThree .ifZero (guardIntro h) (.refl _) (.refl .one)).eqTrans (zeroBranch _ _))

def failure (h : Proof Δ ((descent q s t).good (pack a z)).neg) :
    Failure Δ q s t z a := by
  have bad : Proof Δ (Formula.eq (.ternary .ifZero (guard s t z a) (result q s t z a) .one) .one).neg :=
    .impIntro (.impElim (PRA.under _ h) ((openTest q s t z a).eqTrans assumeEq))
  have info := guardElim (Lift.forceLeft bad)
  exact ⟨info,.impIntro (.impElim (PRA.under _ h) ((PRA.under _ (pass info q)).eqTrans assumeEq))⟩

def success (h : Info Δ s t z a) (ok : Proof Δ ((descent q s t).good (pack a z))) :
    Proof Δ (goal q s t z a) := (pass h q).symmEq.eqTrans ok

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
