import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditChecks

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open ClaimCode TreeScan
open Template (Row pairMove)
open ClaimCode.Matching (linksAt numbers)
open ClaimCode.Path (fromEnv packed component componentOk)
open ClaimCode.Path.ArithmeticRead (directValid)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g m i j k p d x y : Term n}
set_option maxHeartbeats 1250000

open ClaimCode.Path.ArithmeticRead (Equality accepted)
open ClaimCode.Path (raised projectLow projectPlus)
open Translation (split)
open Walk (Action)
open TreeScan.Travel (fst snd pair)
open Bounds (inTerm inAtom inForm)
open SeedDescent.DepthFold (Blueprint Contract Check)
variable {a b t z q : Term n} {back : Bool}

namespace Scope

open ClaimCode.Path.ArithmeticRead.Logic (transfer Link openLink retarget formMove)
open SeedDescent.DepthFold (four)
open ClaimCode.Path.ArithmeticRead (extract)

namespace Rules

def atVar (back : Bool) :=
  let u := lower (SeedDescent.room (.var (n := 6) 0) (.var 1)) (.unary .succ (.var 2))
  termDerivation (variableAt back (m := fst (.var 0)) (d := .var 1) (x := .var 2)
    (localCtx u) (localInput u))

def atZero (back : Bool) :=
  let u := Formula.eq (.var (n := 6) 2) .zero
  termDerivation (literal back (m := fst (.var 0)) (d := .var 1) (x := .var 2)
    (localCtx u) (localInput u))

def oneInput (back : Bool) : Formula 6 :=
  .conj (inTerm (SeedDescent.room (.var 0) (.var 1)) (.var 2))
    ((tests back).term.accepts (.var 0) (.var 1) (.var 2) (.var 4))

def twoInputs (back : Bool) : Formula 6 :=
  .conj (inTerm (SeedDescent.room (.var 0) (.var 1)) (.var 2))
    (.conj (inTerm (SeedDescent.room (.var 0) (.var 1)) (.var 3))
      (.conj ((tests back).term.accepts (.var 0) (.var 1) (.var 2) (.var 4))
        ((tests back).term.accepts (.var 0) (.var 1) (.var 3) (.var 5))))

def atSucc (back : Bool) :=
  let c := localCtx (oneInput back)
  let l := previous (back := back) (r := .var 0) (d := .var 1) c (localInput (oneInput back)).conjRight
  termDerivation (successor c l)

def left (back : Bool) :=
  previous (back := back) (r := .var 0) (d := .var 1) (localCtx (twoInputs back))
    (localInput (twoInputs back)).conjRight.conjRight.conjLeft

def right (back : Bool) :=
  previous (back := back) (r := .var 0) (d := .var 1) (localCtx (twoInputs back))
    (localInput (twoInputs back)).conjRight.conjRight.conjRight

def atPlus (back : Bool) :=
  termDerivation (plus (localCtx (twoInputs back)) (left back) (right back))

def atTimes (back : Bool) :=
  termDerivation (times (localCtx (twoInputs back)) (left back) (right back))

def atSame (back : Bool) :=
  atomDerivation (same (localCtx (twoInputs back)) (left back) (right back))

def atSmaller (back : Bool) :=
  atomDerivation (smaller (localCtx (twoInputs back)) (left back) (right back))

def plan (back : Bool) : Blueprint :=
  ⟨(atVar back).code,(atZero back).code,(atSucc back).code,(atPlus back).code,
    (atTimes back).code,(atSame back).code,(atSmaller back).code,.zero,.zero,.zero,.zero⟩

def cases (back : Bool) : (tests back).Cases (plan back) where
  variableAt := (atVar back).check
  literal := (atZero back).check
  successor := (atSucc back).check
  plus := (atPlus back).check
  times := (atTimes back).check
  same := (atSame back).check
  less := (atSmaller back).check
  atomic := .impIntro (.refl _)
  negative := .impIntro (.refl _)
  bothAt := .impIntro (.refl _)
  existsAt := .impIntro (.refl _)

def output (back : Bool) (r d x : Term n) :=
  (plan back).rules.atom r d x

def proveAt (back : Bool) (r d : Term n) (ok : Proof Δ (inAtom (SeedDescent.room r d) x)) :
    Proof Δ (atomLaw back r d x (output back r d x)) := by
  rw [← atomAccept]
  exact (tests back).atom.decode ((cases back).laws.atomProof r d ok)

end Rules

end Scope

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
