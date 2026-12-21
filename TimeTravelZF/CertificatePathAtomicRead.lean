import TimeTravelZF.CertificatePathLessLink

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

def act (back : Bool) (d x y : Term n) (F : Term n → Term n) :=
  if back then Action.form (.inst x) d (Action.form (.inst y) (.unary .succ d) (F (.unary .succ d)))
  else Action.form (.inst (packed x y)) d (F d)

def formula (back : Bool) (d x y a : Term n) := act back d x y (TupleSyntax.translated a)
def atom (back : Bool) (d x y a : Term n) := act back d x y (TupleSyntax.atomic a)

def formMove (d t : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Action.form (.inst t) d a) (Action.form (.inst t) d b)) :=
  mapThree (Substitution.scanWith Substitution.formulaStep) h (.refl d) (.refl t)

def equalRead (back : Bool) (d x y a b : Term n) :
    Proof Δ (.eq (atom back d x y (split .zero a b))
      (equals (readTerm back d x y a) (readTerm back d x y b))) := by
  have h := fun (t j : Term n) => (formMove (Δ := Δ) j t (TupleSyntax.sameEq a b j)).eqTrans
    (Action.atom _ _ _ _)
  cases back with
  | false => exact h _ _
  | true => exact (formMove d x (h _ _)).eqTrans (Action.atom _ _ _ _)

def negateAction (r : Action n) (h : Proof Δ (.eq (r.form d a) b)) :
    Proof Δ (.eq (r.form d (Assembly.neg a)) (Assembly.neg b)) :=
  (r.connective 2 (by decide) (by decide) d a bottom).eqTrans (pairMove 3 h (r.falsum d))

def lessAction (r : Action n) (d a b : Term n) :
    Proof Δ (.eq (r.form d (less a b)) (less (r.term d a) (r.term d b))) :=
  negateAction r ((r.atom _ _ _).eqTrans (pairMove 1 (binAction r _ (.refl _) (.refl _))
    (Template.Root.fixedZero _ _)))

def lessRead (back : Bool) (d x y a b : Term n) :
    Proof Δ (.eq (atom back d x y (split .one a b))
      (less (readTerm back d x y a) (readTerm back d x y b))) := by
  have h := fun (t j : Term n) => (formMove (Δ := Δ) j t (TupleSyntax.smallerEq a b j)).eqTrans
    (lessAction _ _ _ _)
  cases back with
  | false => exact h _ _
  | true => exact (formMove d x (h _ _)).eqTrans (lessAction _ _ _ _)

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path