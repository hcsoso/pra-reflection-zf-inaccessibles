import TimeTravelZF.CertificatePathSubstitution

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

def slide (i x : Term n) :
    Proof Δ (.eq (drop (.unary .succ i) x) (drop i (unary .rightCode x))) := by
  let A := Formula.eq (drop (.unary .succ (.var 0)) (rise x))
    (drop (.var 0) (rise (unary .rightCode x)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact (dropNext .zero x).eqTrans ((unaryMove .rightCode (dropZero x)).eqTrans (dropZero _).symmEq)
    · simp only [A,drop,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro ?_
      exact (dropNext _ _).eqTrans ((unaryMove .rightCode (.logical (.premise .zero))).eqTrans
        (dropNext _ _).symmEq)
  have e := Proof.allElim i h
  simp only [A,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] at e
  exact e

def dropInst (i d t x : Term n) :
    Proof Δ (.eq (.ternary Substitution.expr (drop i x) d t)
      (drop i (.ternary Substitution.expr x d t))) := by
  let A := Formula.eq (.ternary Substitution.expr (drop (.var 0) (rise x)) (rise d) (rise t))
    (drop (.var 0) (rise (.ternary Substitution.expr x d t)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero]
      exact (mapThree Substitution.expr (dropZero _) (.refl _) (.refl _)).eqTrans (dropZero _).symmEq
    · simp only [A,drop,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_ternary,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro ?_
      refine (Action.substTerm _ _ _).eqTrans ((Template.Root.congr (.inst (rise t)) (rise d)
        (dropNext _ _)).eqTrans ?_)
      exact (unaryAction .rightCode _ ((Action.substTerm _ _ _).symmEq.eqTrans
        (.logical (.premise .zero)))).eqTrans (dropNext _ _).symmEq
  have e := Proof.allElim i h
  simp only [A,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero] at e
  exact e

def componentMove (i : Term n) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (component i x) (component i y)) :=
  unaryMove .leftCode (mapTwo walk (.refl i) h)

def componentInst (i : Term n) (h : Proof Δ (.eq (Action.term (.inst t) d x) y)) :
    Proof Δ (.eq (Action.term (.inst t) d (component i x)) (component i y)) :=
  unaryAction .leftCode _ ((Action.substTerm t d _).symmEq.eqTrans
    ((dropInst i d t x).eqTrans (mapTwo walk (.refl _) ((Action.substTerm t d x).eqTrans h))))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path