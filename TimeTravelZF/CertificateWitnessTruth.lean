import TimeTravelZF.CertificateFoldTruth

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

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

open Maximal (existsCode)
open Assembly (row)

namespace Machine
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

open ArityProgram (formulaArity)
open Script.Scan (needLive)

def truthValid (h : Proof Δ (expression w y)) : Proof Δ (well w (truth a y)) :=
  Instancing.preserves (ClaimCode.truthOk _ _) h

def truthMove (e : Proof Δ (.eq a b)) (u : Proof Δ (.eq x y)) :
    Proof Δ (.eq (truth a x) (truth b y)) :=
  mapTwo Substitution.instantiate (mapOne ClaimCode.truthP e) u

def truthNeg (y : Term n) (ok : Proof Δ (inForm i (cons .one a))) :
    Proof Δ (.eq (truth (cons .one a) y) (Assembly.neg (truth a y))) := by
  have child := readTruth y (Bounds.transport (Bounds.negativeArity a) ok)
  exact (readTruth y ok).eqTrans ((formMove _ _ (TupleSyntax.negEq _ _)).eqTrans
    (negateAction _ child.symmEq))

def truthAnd (y : Term n) (ok : Proof Δ (inForm i (split (.numeral 2) a b))) :
    Proof Δ (.eq (truth (split (.numeral 2) a b) y) (Assembly.conj (truth a y) (truth b y))) := by
  have both := Bounds.splitAt (Bounds.andArity a b) ok
  have l := readTruth y both.conjLeft
  have r := readTruth y both.conjRight
  exact (readTruth y ok).eqTrans ((formMove _ _ (TupleSyntax.andEq _ _ _)).eqTrans
    ((Action.connective _ 1 (by decide) (by decide) _ _ _).eqTrans (pairMove 2 l.symmEq r.symmEq)))

def substituteAt (d : Term n) (h : Proof Δ (expression w y))
    (z : Proof Δ (well (.unary .succ (Descent.room w d)) a)) :
    Proof Δ (well (Descent.room w d) (Action.form (.inst y) d a)) := by
  let env := TreeScan.Travel.pair w y
  have l := pairFields.left (Γ := Δ) w y
  have r := pairFields.right (Γ := Δ) w y
  have ok : Proof Δ (Instancing.usable env) := (mapTwo Expression.valid r l).eqTrans h
  have eq := mapTwo .add l (.refl d)
  have s := (Instancing.run Instancing.localStep env d a ok).conjRight.conjRight.impElim
    ((mapTwo Sentence.valid (.refl a) (mapOne .succ eq)).eqTrans z)
  have e := mapThree (Substitution.scanWith Substitution.formulaStep) (.refl a) (.refl d) r.symmEq
  exact (mapTwo Sentence.valid e eq.symmEq).eqTrans s

def bodyValid (h : Proof Δ (expression w y)) (ok : Proof Δ (inForm i a)) :
    Proof Δ (well (.unary .succ w) (body a y)) := by
  have z := (TupleSyntax.forms.prove TupleSyntax.formLocal w .one a).impElim
    (TupleSyntax.mask _ (needLive ok))
  have eq := (addSucc (Δ := Δ) w .zero).eqTrans (mapOne .succ (addZero w))
  exact (mapTwo Sentence.valid (.refl _) eq.symmEq).eqTrans (substituteAt .one h z)

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path