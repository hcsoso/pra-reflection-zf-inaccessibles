import TimeTravelZF.CertificatePathPair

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

def dropShift (i d x : Term n) :
    Proof Δ (.eq (.binary Shift.expr (drop i x) d)
      (drop i (.binary Shift.expr x d))) := by
  let A := Formula.eq (.binary Shift.expr (drop (.var 0) (rise x)) (rise d))
    (drop (.var 0) (rise (.binary Shift.expr x d)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      exact (mapTwo Shift.expr (dropZero _) (.refl _)).eqTrans (dropZero _).symmEq
    · simp only [A,drop,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro ?_
      refine (Action.shiftTerm _ _).eqTrans ((Template.Root.congr .shift (rise d)
        (dropNext _ _)).eqTrans ?_)
      exact (unaryAction .rightCode _ ((Action.shiftTerm _ _).symmEq.eqTrans
        (.logical (.premise .zero)))).eqTrans (dropNext _ _).symmEq
  have e := Proof.allElim i h
  simp only [A,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] at e
  exact e


def componentShift (i : Term n) (h : Proof Δ (.eq (Action.term .shift d x) y)) :
    Proof Δ (.eq (Action.term .shift d (component i x)) (component i y)) :=
  unaryAction .leftCode _ ((Action.shiftTerm d _).symmEq.eqTrans
    ((dropShift i d x).eqTrans (mapTwo walk (.refl _) ((Action.shiftTerm d x).eqTrans h))))

def projectSlots {m : Nat} (τ : Pattern.Slots n m) (i : Term n) : Pattern.Slots n m :=
  fun d j => component i (τ d j)

def projections {m : Nat} {τ : Pattern.Slots n m} (v : Admissible Δ τ w) (i : Term n) :
    Admissible Δ (projectSlots τ i) w where
  valid d j := componentOk i (v.valid d j)
  stable := {
    shift := fun d j le k => componentShift i (v.stable.shift d j le k)
    subst := fun d j le k t => componentInst i (v.stable.subst d j le k t)
  }

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path