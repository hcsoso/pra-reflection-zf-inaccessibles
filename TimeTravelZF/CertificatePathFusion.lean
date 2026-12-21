import TimeTravelZF.CertificatePathVector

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

def raiseApp (d a b x : Term n) :
    Proof Δ (.eq (raised d (appCode a b x)) (appCode a b (vector d x))) := by
  let A : Term (n+1) := raised (.var 0) (appCode (rise a) (rise b) (rise x))
  let B : Term (n+1) := (appCode (rise a) (rise b) (vector (.var 0) (rise x)))
  have h : Proof Δ ((Formula.eq A B).instantiate d) := by
    refine eqInd A B d ?_ ?_
    · simp only [A,B,raised,vector,appCode,cons,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact (Walk.raisedZero _).eqTrans (appMove _ _ (vectorZero _)).symmEq
    · simp only [A,B,raised,vector,appCode,cons,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact (raisedStep _ _).eqTrans ((Template.Root.congr .shift .zero assumeEq).eqTrans
        (Template.Root.app .shift _ _ (vectorStep _ _).symmEq))
  simpa only [A,B,raised,vector,appCode,ref,cons,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_zero,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using h

def raiseRef (d x : Term n) :
    Proof Δ (.eq (raised d (ref x)) (ref (.binary .add x d))) := by
  let A : Term (n+1) := raised (.var 0) (ref (rise x))
  let B : Term (n+1) := (ref (.binary .add (rise x) (.var 0)))
  have h : Proof Δ ((Formula.eq A B).instantiate d) := by
    refine eqInd A B d ?_ ?_
    · simp only [A,B,raised,ref,cons,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact (Walk.raisedZero _).eqTrans (mapTwo .nodeCode (.refl _) (addZero _)).symmEq
    · simp only [A,B,raised,ref,cons,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact (raisedStep _ _).eqTrans ((Template.Root.congr .shift .zero assumeEq).eqTrans
        ((Recover.shiftHigh (withinFromSub (zeroSub _))).eqTrans
          (mapTwo .nodeCode (.refl _) (addSucc _ _)).symmEq))
  simpa only [A,B,raised,vector,appCode,ref,cons,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_zero,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using h

def raisePair (d x y : Term n) :
    Proof Δ (.eq (raised d (packed x y)) (packed (raised d x) (raised d y))) :=
  (raiseApp _ _ _ _).eqTrans (appMove _ _ ((vectorCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) ((vectorCons _ _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (vectorNil _))))))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path