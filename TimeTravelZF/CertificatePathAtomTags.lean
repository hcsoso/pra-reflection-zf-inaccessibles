import TimeTravelZF.CertificatePathAtomCheck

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

namespace Atomic
open Bounds (inAtom)
open Script.Scan (needLive)
open ArityProgram (atomArity)

def hd (a : Term n) := fst (.unary .pred a)
def tl (a : Term n) := snd (.unary .pred a)
def lhsAt (a : Term n) := fst (tl a)
def rhsAt (a : Term n) := snd (tl a)

def parts (h : Proof Δ (inAtom i a)) :
    Proof Δ (.eq a (cons (hd a) (tl a))) := by
  have nz : Proof Δ (nonzeroTerm a) :=
    .impIntro (.impElim (PRA.under _ (needLive h))
      ((mapOne atomArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.atomRows)))
  exact (PairRange.nonempty nz).symmEq

def tagLimit (h : Proof Δ (inAtom i a)) :
    Proof Δ (.imp (Formula.eq (hd a) .zero).neg (.eq (hd a) .one)) := by
  let j := hd a
  let k := Term.unary .pred j
  let H := nonzeroTerm j
  have u : Proof (H :: Δ) (.eq j (.unary .succ k)) :=
    (zeroCases j).impElim (.logical (.premise .zero))
  refine .impIntro (casesOf (zeroCases k) ?_ ?_)
  · exact (PRA.under _ u).eqTrans (mapOne .succ (.logical (.premise .zero)))
  · let E := Formula.eq k (.unary .succ (.unary .pred k))
    have bad : Proof (E :: H :: Δ) (.eq j (.unary .succ (.unary .succ (.unary .pred k)))) :=
      (PRA.under _ u).eqTrans (mapOne .succ (.logical (.premise .zero)))
    have e := (PRA.under E (PRA.under H (parts h))).eqTrans (mapTwo .nodeCode bad (.refl _))
    exact .absurd (.impElim (PRA.under _ (PRA.under _ (needLive h)))
      ((mapOne atomArity e).eqTrans (Bounds.overflow Bounds.atomRows (.unary .pred k) (tl a))))

def atomMove (back : Bool) (d x y : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (atom back d x y a) (atom back d x y b)) := by
  cases back with
  | false => exact formMove _ _ (mapTwo Projected.atomP h (.refl _))
  | true => exact formMove _ _ (formMove _ _ (mapTwo Projected.atomP h (.refl _)))

def verifyBranch (f back : Bool) (ctx : Proof Δ (envOk (Descent.room w d) g))
    (l : Proof Δ (expression w x)) (r : Proof Δ (expression w y))
    (h : Proof Δ (inAtom i a)) (eq : Proof Δ (.eq (hd a) (tag f))) :
    Proof Δ (transfer (Descent.room w d) g (atom back d x y a) (atom (!back) d x y a)
      (proofAt f back w g d x y (lhsAt a) (rhsAt a))) := by
  have e := (parts h).eqTrans (mapTwo .nodeCode eq (PairRange.allPairs (tl a)).symmEq)
  have ok := Bounds.transport (mapOne atomArity e) h
  exact retarget (atomMove _ _ _ _ e) (atomMove _ _ _ _ e) (verify f back ctx l r ok)

end Atomic

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path