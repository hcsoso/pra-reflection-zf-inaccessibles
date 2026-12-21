import TimeTravelZF.CertificateWitnessTruth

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

namespace Eigen
open Recover (fresh)
open Descent (room)

def up (y : Term n) := Term.binary Shift.expr y .zero

def slideRaise (i x : Term n) :
    Proof Δ (.eq (raised (.unary .succ i) x) (raised i (up x))) := by
  let A := Formula.eq (raised (.unary .succ (.var 0)) (rise x))
    (raised (.var 0) (rise (up x)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,raised,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (raisedStep .zero x).eqTrans ((Template.Root.congr .shift .zero (Walk.raisedZero x)).eqTrans
        ((Action.shiftTerm .zero x).symmEq.eqTrans (Walk.raisedZero _).symmEq))
    · simp only [A,raised,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro ?_
      exact (raisedStep _ _).eqTrans ((Template.Root.congr .shift .zero (.logical (.premise .zero))).eqTrans
        (raisedStep _ _).symmEq)
  have e := Proof.allElim i h
  simp only [A,raised,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] at e
  exact e


def raisedCancel (d : Term n) (h : Proof Δ (expression w y)) :
    Proof Δ (.eq (Action.term (.inst fresh) d (raised (.unary .succ d) (up y)))
      (raised (.unary .succ d) y)) :=
  (Fusion.cancel fresh (withinFromSub (diffSelf d)) (Instancing.shiftOk h)).eqTrans (slideRaise _ _).symmEq

end Eigen

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path