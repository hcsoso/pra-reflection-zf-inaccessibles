import TimeTravelZF.SeparateEmit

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

open Source.Skeleton (formP context dummy)

def fixedCongr (i : Nat) (e : Proof Δ (.eq (.app p xs) (.app u xs))) :
    Proof Δ (.eq (.app (fixed i p) xs) (.app (fixed i u) xs)) :=
  (fixedEq i e).eqTrans (fixedEq i (Proof.refl _)).symmEq

def andCongr (e : Proof Δ (.eq (.app p xs) (.app u xs)))
    (r : Proof Δ (.eq (.app v xs) (.app g xs))) :
    Proof Δ (.eq (.app (both p v) xs) (.app (both u g) xs)) :=
  (joined e r).eqTrans (joined (Proof.refl _) (Proof.refl _)).symmEq

def iffCongr (e : Proof Δ (.eq (.app p xs) (.app u xs)))
    (r : Proof Δ (.eq (.app v xs) (.app g xs))) :
    Proof Δ (.eq (.app (Witness.equiv p v) xs) (.app (Witness.equiv u g) xs)) :=
  andCongr (fixedCongr 8 (andCongr e (fixedCongr 8 r)))
    (fixedCongr 8 (andCongr r (fixedCongr 8 e)))

def initialEq (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.app (context seed 0 initialCtx) xs) (.app (goal (fixed 10 law)) xs)) := by
  have hole := (filled 0 2 sc e).eqTrans (Transfer.arg 0 3 sc e).symmEq
  have t := iffCongr (Proof.refl (.app (rawMem 1) xs))
    (andCongr (Proof.refl (.app (rawMem 2) xs)) hole)
  have same := fixedCongr 8 (fixedCongr 10 (fixedCongr 8 (fixedCongr 10 (fixedCongr 8 t))))
  exact (binaryComp .nodeCode _ _ xs same (numeralEquation xs 0)).eqTrans
    (Close.singletonEq (Proof.refl _)).symmEq

def rawChecked (extra : Program 3) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (Checked (scanWith extra) xs rawProof (goal (fixed 10 law))) :=
  transport (.refl _) (initialEq sc e).symmEq
    (run extra sc e 0 initialCtx Source.Skeleton.raw.erase Source.Skeleton.raw.checked readyRaw)

/-- The structural PRA deduction required by the Separation field of
Raise.Proofs. All compiler-specific premises have been discharged. -/
def separationBase (extra : Program 3) (k a : Term n) (sc : Proof Δ (fitsAt (Ax.limit 7 k) a)) :
    Proof Δ (Single.rawAt (scanWith extra) (.binary Source.Family.separationBase a k)
      (Close.goalCtx (.unary Close.sep a))) :=
  base (extras extra) k a sc (rawChecked extra sc (.equation (.proj 0 _)))

def Replacement (extra : Program 3) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (k a : Term m),
      Proof Γ (fitsAt (Ax.limit 8 k) a) →
      Proof Γ (Single.rawAt (scanWith extra) (.binary Source.replacementBase a k)
        (Close.goalCtx (.unary Close.rep a)))

def schemas (extra : Program 3) (replacement : Replacement extra) :
    Raise.Proofs (scanWith extra) where
  separation := separationBase extra
  replacement := replacement

def allRows (extra : Program 3) (replacement : Replacement extra) : rows (scanWith extra) :=
  Match.assemble (extra := Witness.append 10 (extras extra)) (schemas extra replacement)

def refutation (extra : Program 3) (replacement : Replacement extra) (z : Term n)
    (ok : Proof Δ (.eq (.unary refuteZF z) .one)) :
    Proof Δ (provesAt (scanWith extra) (.unary (Source.compileWith Source.sourceBuilder) z) .zero) :=
  normalizedRefutation (allRows extra replacement) z ok

def conclusion (extra : Program 3) (replacement : Replacement extra) (z b : Term n)
    (ok : Proof Δ (.eq (.binary checkZF z b) .one)) :
    Proof Δ (provesAt (scanWith extra) (conclusionAddress z b) (deniedCtx (rendered b) .zero)) :=
  normalizedConclusion (allRows extra replacement) z b ok

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
