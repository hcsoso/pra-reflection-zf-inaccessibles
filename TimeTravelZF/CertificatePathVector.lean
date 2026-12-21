import TimeTravelZF.CertificatePathRaise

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

def vectorNil (d : Term n) :
    Proof Δ (.eq (vector d .zero) .zero) := by
  let A : Term (n+1) := vector (.var 0) .zero
  let B : Term (n+1) := .zero
  have h : Proof Δ ((Formula.eq A B).instantiate d) := by
    refine eqInd A B d ?_ ?_
    · simp only [A,B,vector,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_zero,Term.subst,Fin.cases_zero]
      exact vectorZero _
    · simp only [A,B,vector,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_zero,Term.subst,Fin.cases_zero]
      exact (vectorStep _ _).eqTrans ((vectorMove .shift .zero assumeEq).eqTrans
        (Action.empty .shift _))
  simpa only [A,B,raised,vector,appCode,ref,cons,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_zero,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using h

def vectorCons (d x y : Term n) :
    Proof Δ (.eq (vector d (cons x y)) (cons (raised d x) (vector d y))) := by
  let A : Term (n+1) := vector (.var 0) (cons (rise x) (rise y))
  let B : Term (n+1) := (cons (raised (.var 0) (rise x)) (vector (.var 0) (rise y)))
  have h : Proof Δ ((Formula.eq A B).instantiate d) := by
    refine eqInd A B d ?_ ?_
    · simp only [A,B,raised,vector,cons,Formula.instantiate,Formula.subst,
        Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]
      exact (vectorZero _).eqTrans (mapTwo .nodeCode (Walk.raisedZero _) (vectorZero _)).symmEq
    · simp only [A,B,raised,vector,cons,atSuccessor,Formula.subst,
        Term.subst_binary,stepRise,Term.subst,Fin.cases_zero]
      exact (vectorStep _ _).eqTrans ((vectorMove .shift .zero assumeEq).eqTrans
        ((Action.link .shift _ _ _).eqTrans
          (mapTwo .nodeCode (raisedStep _ _).symmEq (vectorStep _ _).symmEq)))
  simpa only [A,B,raised,vector,appCode,ref,cons,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_zero,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using h

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path