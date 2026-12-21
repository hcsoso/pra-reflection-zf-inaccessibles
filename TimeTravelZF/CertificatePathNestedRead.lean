import TimeTravelZF.CertificatePathNestedFree

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

def bindCase (A : Term n → Term n) (d i : Term n) (G : Ambient Δ (Descent.room w d))
    (free : Row Δ (Descent.room w d) (G.tail 0) (A (.binary .add d (.binary .sub i d))))
    (move : ∀ {Γ : List (Formula n)} {a b : Term n}, Proof Γ (.eq a b) → Proof Γ (.eq (A a) (A b)))
    (localRead : ∀ {Γ : List (Formula n)}, Proof Γ (lower d (.unary .succ i)) →
      Proof Γ (.eq (equals (ref i) (ref i)) (A i))) :
    Row Δ (Descent.room w d) (G.tail 0) (A i) := by
  let u := Term.binary .sub d i
  let code := row (Descent.room w d) (G.tail 0) (equals (ref i) (ref i)) 13 .zero
  refine ⟨.ternary .ifZero u free.code code, casesOf (zeroCases u) ?_ ?_⟩
  · have e : Proof (.eq u .zero :: Δ) (.eq u .zero) := assumeEq
    have q := (mapThree .ifZero e (.refl free.code) (.refl code)).eqTrans (zeroBranch _ _)
    have k : Proof (.eq u .zero :: Δ) (.eq (.binary .add d (.binary .sub i d)) i) :=
      withinFromSub e
    exact (mapOne (course Base.proofStep) q).eqTrans ((PRA.under _ free.check).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (move k))))
  · let H := Formula.eq u (.unary .succ (.unary .pred u))
    have e : Proof (H :: Δ) H := assumeEq
    have lt := TreeScan.bigger (liveEq e.symmEq (.succNotZero _))
    have low : Proof (H :: Δ) (lower (Descent.room w d) d) := withinOf (addComm d w)
    have c := reflRow (PRA.under H (G.valid 0)) (variableOk (extendBound low lt))
    have q := (mapThree .ifZero e (.refl free.code) (.refl code)).eqTrans (succBranch _ _ _)
    exact (mapOne (course Base.proofStep) q).eqTrans (c.eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (localRead lt))))

def bindForward (d i : Term n) (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (G : Ambient Δ (Descent.room w d)) :
    Row Δ (Descent.room w d) (G.tail 0) (forwardEq i d x y) := by
  refine bindCase (fun a => forwardEq a d x y) d i G (forwardEqPlus _ _ l r G)
    (fun e => forwardEqMove d x y e) ?_
  intro Γ h
  exact pairMove 1 (projectLow _ h).symmEq (insideLow _ _ h).symmEq

def bindReverse (d i : Term n) (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (G : Ambient Δ (Descent.room w d)) :
    Row Δ (Descent.room w d) (G.tail 0) (reverseEq i d x y) := by
  refine bindCase (fun a => reverseEq a d x y) d i G (reverseEqPlus _ _ l r G)
    (fun e => reverseEqMove d x y e) ?_
  intro Γ h
  exact pairMove 1 (insideLow _ _ h).symmEq (projectLow _ h).symmEq

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path