import TimeTravelZF.CertificatePathTermScan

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

def ready (e : Term n) := Formula.conj (expression (base e) (firstArg e))
  (.conj (expression (base e) (lastArg e)) (envOk (size e) (context e)))

def result (back : Bool) (a e : Term n) :=
  accepted (size e) (context e) (value back e a) (value (!back) e a) (run back a e)

def law (back : Bool) (a s : Term n) :=
  Formula.imp (ready (fst s)) (.imp (inTerm (snd s) a) (result back a (fst s)))

def template (back : Bool) := law (n := 2) back (.var 0) (.var 1)
def test (back : Bool) := normalize (Test.code (template back))

theorem plain (back : Bool) : QuantifierFree (template back) :=
  .imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.imp (.imp (.eq _ _) .falsum)
    (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))

theorem specialized (back : Bool) (a s : Term n) :
    (template back).subst (Scan.slots a s) = law back a s := by
  simp only [template,law,ready,result,accepted,checked,seq,equals,cons,expression,envOk,
    inTerm,Bounds.valid,Bounds.fitsWidth,nonzeroTerm,Formula.neg,scopeValue,run,size,Descent.room,
    context,base,firstArg,lastArg,depth,fst,snd,Formula.subst,valueSub,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst,Scan.slots,Fin.cases_zero]
  rfl

def encode (h : Proof Δ (law back a s)) : Proof Δ (Prefix.holds (test back) a s) := by
  rw [← specialized] at h
  exact give ((Test.correct _ (plain back)).give h)

def decode (h : Proof Δ (Prefix.holds (test back) a s)) : Proof Δ (law back a s) := by
  rw [← specialized]
  exact (Test.correct _ (plain back)).take (take h)

def prior (back : Bool) (a s : Term n) := Prefix.below (test back) a s

def use (h : Proof Δ (prior back a s)) (v : Proof Δ (ready (fst s)))
    (lt : Proof Δ (lower a (.unary .succ b))) (ok : Proof Δ (inTerm (snd s) b)) :
    Proof Δ (result back b (fst s)) :=
  ((decode (Prefix.get _ h lt)).impElim v).impElim ok

def valueMove (back : Bool) (e : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (value back e a) (value back e b)) := by
  cases back with
  | false => exact Template.Root.congr _ _ (mapTwo Projected.termP h (.refl _))
  | true => exact Template.Root.congr _ _ (Template.Root.congr _ _ (mapTwo Projected.termP h (.refl _)))

def move (h : Proof Δ (.eq a b)) (v : Proof Δ (result back b e)) :
    Proof Δ (result back a e) :=
  changeCode (mapTwo (scan (step back)) h (.refl e))
    (changeEnds (valueMove _ e h) (valueMove _ e h) v)

end Traverse

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path