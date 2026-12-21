import TimeTravelZF.CertificateQuoteLiteralCorrect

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

def unary (p : Program 1) (x : Term n) :=
  appCode .one (.numeral (program p)) (cons x .zero)

def unaryMove (p : Program 1) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (unary p x) (unary p y)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _))))

def unaryAction (p : Program 1) (r : Action n) (h : Proof Δ (.eq (r.term d x) y)) :
    Proof Δ (.eq (r.term d (unary p x)) (unary p y)) :=
  Template.Root.app r _ _ ((r.link d x .zero).eqTrans (mapTwo .nodeCode h (r.empty d)))

def walk := Program.recNat (.proj (0 : Fin 1)) rightStep
def drop (i t : Term n) := Term.binary walk i t
def component (i t : Term n) := unary .leftCode (drop i t)

def dropZero (t : Term n) : Proof Δ (.eq (drop .zero t) t) := by
  let xs : Fin 1 → Term n := Fin.cases t Fin.elim0
  exact (recBase t (.proj 0) rightStep).eqTrans (.equation (.proj 0 xs))

def dropNext (i d : Term n) :
    Proof Δ (.eq (drop (.unary .succ i) d)
      (appCode .one (.numeral (program .rightCode)) (cons (drop i d) .zero))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (drop i d) (Fin.cases d Fin.elim0))
  have h : Proof Δ (.eq (.app (.proj 1) xs) (drop i d)) := .equation (.proj 1 xs)
  exact (recStep i d (.proj 0) rightStep).eqTrans
    (pairAt (constantAt 1 xs) (pairAt (constantAt 1 xs)
      (pairAt (constantAt (program .rightCode) xs) (pairAt h (constantAt 0 xs)))))


def readAt (i d : Term n) :
    Proof Δ (.eq (.binary read i d) (unary .leftCode (.binary path i d))) := by
  let xs := Scan.slots i d
  exact wrapAt 1 (wrapAt 1 (wrapAt (program .leftCode)
    (pairAt (Proof.refl (Δ := Δ) (.app path xs)) (constantAt 0 xs))))

def dropOk (w d i : Term n) :
    Proof Δ (.imp (expression w d) (expression w (drop i d))) := by
  let A := Formula.imp (expression (rise w) (rise d))
    (expression (rise w) (drop (.var 0) (rise d)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,drop,expression,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (moveExpr (dropZero _) (.logical (.premise .zero)))
    · simp only [A,drop,expression,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (moveExpr (dropNext _ _) (appOne .rightCode
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))
  simpa only [A,drop,expression,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def componentOk (i : Term n) (h : Proof Δ (expression w t)) :
    Proof Δ (expression w (component i t)) := appOne .leftCode ((dropOk w t i).impElim h)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path