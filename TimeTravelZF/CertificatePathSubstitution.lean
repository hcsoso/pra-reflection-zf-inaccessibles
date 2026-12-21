import TimeTravelZF.CertificatePathComponent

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

open Walk (lift parameter source depth triple substOpen)

def atIndex (d t : Term n) :
    Proof Δ (.eq (Action.term (.inst t) d (cons .zero d)) (.binary Substitution.raise d t)) := by
  let v := cons .zero d
  let xs := triple Substitution.step v d t
  have s := source (Δ := Δ) (parameter t) v d
  have p := lift (MP.right s)
  have q := lift (depth (Δ := Δ) (parameter t) v d)
  have e := (binaryComp .sub _ _ xs q p).eqTrans (diffSelf d)
  have e' := (binaryComp .sub _ _ xs p q).eqTrans (diffSelf d)
  refine (substOpen _ _ _).eqTrans (takeZero _ Substitution.variableP _ xs (lift (MP.left s)) ?_)
  exact takeZero _ _ _ xs e (takeZero _ _ _ xs e'
    (binaryComp Substitution.raise _ (.proj 2) xs q (.equation (.proj 2 xs))))

def moved (i d t : Term n) :=
  Formula.eq (.ternary Substitution.expr (.binary path i d) d t)
    (drop i (.binary Substitution.raise d t))

def moveStart (d t : Term n) : Proof Δ (moved .zero d t) :=
  (Action.substTerm _ _ _).eqTrans ((Template.Root.congr (.inst t) d (startEq d)).eqTrans
    ((atIndex d t).eqTrans (dropZero _).symmEq))

def moveStep (h : Proof Δ (moved i d t)) : Proof Δ (moved (.unary .succ i) d t) := by
  have prev := (Action.substTerm t d (.binary path i d)).symmEq.eqTrans h
  have left := (Action.substTerm (Δ := Δ) t d _).eqTrans
    (Template.Root.congr (.inst t) d (nextEq i d))
  exact left.eqTrans ((unaryAction .rightCode (.inst t) prev).eqTrans (dropNext _ _).symmEq)

def movePath (i d t : Term n) : Proof Δ (moved i d t) := by
  let A := moved (.var 0) (rise d) (rise t)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,moved,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero]
      exact moveStart _ _
    · simp only [A,moved,drop,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_ternary,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (moveStep (i := .var 0) (d := rise d) (t := rise t) (.logical (.premise .zero)))
  have e := Proof.allElim i h
  simp only [A,moved,drop,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero] at e
  exact e

def moveRead (i d t : Term n) :
    Proof Δ (.eq (Action.term (.inst t) d (.binary read i d))
      (component i (.binary Substitution.raise d t))) :=
  (Template.Root.congr (.inst t) d (readAt i d)).eqTrans
    (unaryAction .leftCode (.inst t) ((Action.substTerm _ _ _).symmEq.eqTrans (movePath i d t)))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path