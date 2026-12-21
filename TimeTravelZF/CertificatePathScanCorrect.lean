import TimeTravelZF.CertificatePathScanVerified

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

namespace Traverse
open Translation (split fromTail fromLeft fromRight leftAt rightAt)
variable {e : Term n} {back : Bool}

open Script.Scan (scopeValue needLive)
open ArityProgram (termArity)
open Bounds (inTerm)
open Descent (bump bumpZero bumpNext normalize give take)
variable {s : Term n}

def openLaw (back : Bool) (w g d x y a i p : Term n) :=
  Formula.imp (.conj (expression w x) (.conj (expression w y) (envOk (Descent.room w d) g)))
    (.imp (inTerm i a) (claim back w g d x y a p))

def schema (back : Bool) :=
  openLaw (n := 8) back (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

theorem schemaFree (back : Bool) : QuantifierFree (schema back) :=
  .imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.imp (.imp (.eq _ _) .falsum)
    (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))

def inputs (w g d x y a i p : Term n) : Fin 8 → Term n :=
  Binary.args w g d x y a i p

theorem schemaSub (back : Bool) (w g d x y a i p : Term n) :
    (schema back).subst (inputs w g d x y a i p) = openLaw back w g d x y a i p := by
  cases back <;>
    simp only [schema,openLaw,claim,accepted,checked,seq,equals,cons,expression,envOk,
      inTerm,Bounds.valid,Bounds.fitsWidth,nonzeroTerm,Formula.neg,scopeValue,Descent.room,
      readTerm,packed,SourceProgram.Checked.combine,appCode,TupleSyntax.arithmetic,
      Walk.Action.term,Walk.left,Walk.value,Walk.Action.mode,Walk.parameter,
      Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,
      Term.subst_zero,numberSubst,Term.subst,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false] <;> rfl

open TreeScan.Travel (pair)
def pack (w g d x y : Term n) := pair (pair w g) (pair d (pair x y))

def emit (back : Bool) (w g d x y a : Term n) := run back a (pack w g d x y)

def projectInputs (back : Bool) (a s : Term n) :=
  inputs (base (fst s)) (context (fst s)) (depth (fst s)) (firstArg (fst s))
    (lastArg (fst s)) a (snd s) (run back a (fst s))

def decodeInputs (back : Bool) (w g d x y a i : Term n) (k : Fin 8) :
    Proof Δ (.eq (projectInputs back a (pair (pack w g d x y) i) k)
      (inputs w g d x y a i (emit back w g d x y a) k)) := by
  let e := pack w g d x y
  have z := pairFields.left (Γ := Δ) e i
  have l := (mapOne .leftCode z).eqTrans (pairFields.left (pair w g) (pair d (pair x y)))
  have r := (mapOne .rightCode z).eqTrans (pairFields.right (pair w g) (pair d (pair x y)))
  have t := (mapOne .rightCode r).eqTrans (pairFields.right d (pair x y))
  refine Fin.cases ((mapOne .leftCode l).eqTrans (pairFields.left _ _)) (fun k => ?_) k
  refine Fin.cases ((mapOne .rightCode l).eqTrans (pairFields.right _ _)) (fun k => ?_) k
  refine Fin.cases ((mapOne .leftCode r).eqTrans (pairFields.left _ _)) (fun k => ?_) k
  refine Fin.cases ((mapOne .leftCode t).eqTrans (pairFields.left _ _)) (fun k => ?_) k
  refine Fin.cases ((mapOne .rightCode t).eqTrans (pairFields.right _ _)) (fun k => ?_) k
  refine Fin.cases (.refl a) (fun k => ?_) k
  refine Fin.cases (pairFields.right e i) (fun k => ?_) k
  exact Fin.cases (mapTwo (scan (step back)) (.refl a) z) (fun k => Fin.elim0 k) k

def checkedLaw (back : Bool) (w g d x y a i : Term n) :
    Proof Δ (openLaw back w g d x y a i (emit back w g d x y a)) := by
  let s := pair (pack w g d x y) i
  have h : Proof Δ ((schema back).subst (projectInputs back a s)) := by
    unfold projectInputs
    rw [schemaSub]
    exact verified back a s
  rw [← schemaSub]
  exact AnswerCode.Route.Compiler.transport (schemaFree back) (decodeInputs back w g d x y a i) h

def certify (back : Bool) (ctx : Proof Δ (envOk (Descent.room w d) g))
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y)) (ok : Proof Δ (inTerm i a)) :
    Proof Δ (claim back w g d x y a (emit back w g d x y a)) :=
  ((checkedLaw _ _ _ _ _ _ _ _).impElim (.conjIntro l (.conjIntro r ctx))).impElim ok

end Traverse

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path