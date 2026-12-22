import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditScope
import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditProjection
import TimeTravelZF.CertificateSessionMinimumSeedDepthCompile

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

def revLaw : Proof (n := 2) [] (.imp (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 0))) :=
  .impIntro (Proof.symmEq (.logical (.premise .zero)))

def reverse (ctx : Proof Δ (envOk w g)) (h : Equality Δ w g x y) :
    Equality Δ w g y x := by
  have v : ∀ j, Proof Δ (expression w (slots x y j)) :=
    fun j => Fin.cases h.left (Fin.cases h.right (fun k => Fin.elim0 k)) j
  let law := Template.Standard.applyFixed (directValid v) (fromEnv ctx) revLaw
  exact ⟨h.right,h.left,⟨_,applyRow ctx (equalsOk h.right h.left) law.check h.proof.check⟩⟩

def branch (u : Term n)
    (h : Equality (.eq u .zero :: Δ) w g x y)
    (r : Equality (.eq u (.unary .succ (.unary .pred u)) :: Δ) w g x y) :
    Equality Δ w g x y := by
  refine ⟨casesOf (zeroCases u) h.left r.left, casesOf (zeroCases u) h.right r.right,
    ⟨.ternary .ifZero u h.proof.code r.proof.code,casesOf (zeroCases u) ?_ ?_⟩⟩
  · have e : Proof (.eq u .zero :: Δ) (.eq u .zero) := assumeEq
    have q := (mapThree .ifZero e (.refl h.proof.code) (.refl r.proof.code)).eqTrans (zeroBranch _ _)
    exact (mapOne (course Base.proofStep) q).eqTrans h.proof.check
  · let H := Formula.eq u (.unary .succ (.unary .pred u))
    have e : Proof (H :: Δ) H := assumeEq
    have q := (mapThree .ifZero e (.refl h.proof.code) (.refl r.proof.code)).eqTrans (succBranch _ _ _)
    exact (mapOne (course Base.proofStep) q).eqTrans r.proof.check

def widthAt (m d : Term n) := Descent.room (baseWidth m) d

def Terms (Δ : List (Formula n)) (back : Bool) (m g d x : Term n) :=
  Equality Δ (widthAt m d) g (readTerm back m d x) (readTerm (!back) m d x)

def boundRead (ctx : Proof Δ (envOk (widthAt m d) g)) (lt : Proof Δ (lower d (.unary .succ x))) :
    Terms Δ false m g d (cons .zero x) := by
  have h := variableOk (extendBound (withinOf (addComm d (baseWidth m))) lt)
  let t : Equality Δ (widthAt m d) g (Recover.ref x) (Recover.ref x) :=
    ⟨h,h,⟨_,reflRow ctx h⟩⟩
  exact t.cast (projectLow _ lt) ((Template.Root.congr .shift d
    (Translation.localEq _ _ (Recover.pos lt))).eqTrans (Recover.shiftLow lt))

def readOffset (lt : Proof Δ (lower (Descent.room m d) (.unary .succ x)))
    (ge : Proof Δ (.eq (.binary .sub d x) .zero)) :
    Proof Δ (lower m (.unary .succ (.binary .sub x d))) := by
  have e := (addSucc (Δ := Δ) d (.binary .sub x d)).eqTrans (mapOne .succ (withinFromSub ge))
  have h := Template.Root.gap (replaceBound (.refl _) e.symmEq lt)
  exact replaceBound (cancelAdd m d) (.refl _) h

def freeRead (ctx : Proof Δ (envOk (widthAt m d) g))
    (lt : Proof Δ (lower (Descent.room m d) (.unary .succ x)))
    (ge : Proof Δ (.eq (.binary .sub d x) .zero)) :
    Terms Δ false m g d (cons .zero x) := by
  let j := Term.binary .sub x d
  have le := withinOf (Δ := Δ) (addZero (baseWidth m))
  have lj := readOffset lt ge
  have left := partialTuple le (withinOf (addZero m))
  have right := variableOk (incBound (incBound lj))
  let t : Equality Δ (widthAt m d) g (component j (raised d (tuple m))) (raised d (arg j)) :=
    ⟨componentOk j (Instancing.raiseOk _ _ left), Instancing.raiseOk _ _ right,
      Projection.project ctx le lj⟩
  have h := withinFromSub ge
  have l := (Path.projectMove d (tuple m) h.symmEq).eqTrans (projectPlus d j (tuple m))
  have u := (Template.Root.congr .shift d (Translation.freeEq x d ge)).eqTrans
    (Recover.shiftHigh (extendBound (Path.Fusion.nextBound x) h))
  have e := (succAdd (Δ := Δ) (.unary .succ j) d).eqTrans (mapOne .succ
    ((succAdd j d).eqTrans (mapOne .succ ((addComm j d).eqTrans h))))
  have r := (Path.raiseRef (Δ := Δ) d (baseWidth j)).eqTrans (mapTwo .nodeCode (.refl _) e)
  exact t.cast l (u.eqTrans r.symmEq)

def variableAt (back : Bool) (ctx : Proof Δ (envOk (widthAt m d) g))
    (lt : Proof Δ (lower (Descent.room m d) (.unary .succ x))) :
    Terms Δ back m g d (cons .zero x) := by
  let u := Term.binary .sub d x
  let H := Formula.eq u .zero
  let K := Formula.eq u (.unary .succ (.unary .pred u))
  have a : Proof (H :: Δ) H := assumeEq
  have b : Proof (K :: Δ) K := assumeEq
  let f := freeRead (PRA.under H ctx) (PRA.under H lt) a
  let l := boundRead (PRA.under K ctx) (bigger (Script.Scan.liveEq b.symmEq (.succNotZero _)))
  let t := branch u f l
  cases back with
  | false => exact t
  | true => exact reverse ctx t

end Scope

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
