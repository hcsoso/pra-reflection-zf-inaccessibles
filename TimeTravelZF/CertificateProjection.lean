import TimeTravelZF.CertificateClaimShell

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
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

def stepFor (f : Nat) :=
  let pair := fun (a b : Program 3) => nodeCode.apply₂ a b
  let tag := fun j (x : Program 3) => pair (constNat 3 j) x
  tag 1 (tag 1 (tag f (pair (.proj 1) (constNat 3 0))))
def start := nodeCode.apply₂ (.zero 1) (.proj 0 : Program 1)
def rightStep := stepFor (program .rightCode)
def path := Program.recNat start rightStep
def read := Target.unary (program .leftCode) path
def projectAt (x : Term n) (i : Nat) := Nat.repeat snd i x

theorem slide (x : Term n) (i : Nat) :
    projectAt (snd x) i = projectAt x (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg snd ih

theorem getVector (x : Term n) {i r : Nat} (h : i < r) :
    (Answers.vector r x).getD i .zero = fst (projectAt x i) := by
  induction i generalizing r x with
  | zero => cases r with
    | zero => omega
    | succ => rfl
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r => exact (ih (snd x) (Nat.lt_of_succ_lt_succ h)).trans (congrArg fst (slide x i))

theorem pathStepFor (f i d : Nat) :
    (Program.recNat start (stepFor f)).eval (two (i+1) d) =
      TI.unaryApp f ((Program.recNat start (stepFor f)).eval (two i d)) := by
  change (stepFor f).eval (three i ((Program.recNat start (stepFor f)).eval (two i d)) d) = _
  simp only [stepFor,app₂,eval_nodeCode,eval_constNat,project,second₃,TI.unaryApp]

theorem pathStep (i d : Nat) :
    path.eval (two (i+1) d) = TI.unaryApp (program .rightCode) (path.eval (two i d)) :=
  pathStepFor _ i d

theorem pathEq (v : Fin n) (i : Nat) :
    path.eval (two i v.val) = term (projectAt (.var v) i) := by
  induction i with
  | zero =>
    change start.eval (Fin.cases v.val Fin.elim0) = _
    rw [start,app₂,eval_nodeCode]
    rfl
  | succ i ih => rw [pathStep,ih]; rfl

theorem readEq (v : Fin n) (i : Nat) :
    read.eval (two i v.val) = term (fst (projectAt (.var v) i)) := by
  rw [read,unaryEq,pathEq]
  rfl

def startEq (d : Term n) : Proof Δ (.eq (.binary path .zero d) (cons .zero d)) := by
  let xs : Fin 1 → Term n := Fin.cases d Fin.elim0
  exact (recBase d start rightStep).eqTrans
    (pairAt (.equation (.zero xs)) (.equation (.proj 0 xs)))

def nextEq (i d : Term n) :
    Proof Δ (.eq (.binary path (.unary .succ i) d)
      (appCode .one (.numeral (program .rightCode)) (cons (.binary path i d) .zero))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (.binary path i d) (Fin.cases d Fin.elim0))
  have h : Proof Δ (.eq (.app (.proj 1) xs) (.binary path i d)) := .equation (.proj 1 xs)
  exact (recStep i d start rightStep).eqTrans
    (pairAt (constantAt 1 xs) (pairAt (constantAt 1 xs)
      (pairAt (constantAt (program .rightCode) xs) (pairAt h (constantAt 0 xs)))))

def pathOk (w d i : Term n) :
    Proof Δ (.imp (lower w (.unary .succ d)) (expression w (.binary path i d))) := by
  let A := Formula.imp (lower (rise w) (.unary .succ (rise d)))
    (expression (rise w) (.binary path (.var 0) (rise d)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,lower,expression,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (moveExpr (startEq _) (variableOk (.logical (.premise .zero))))
    · simp only [A,lower,expression,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (moveExpr (nextEq _ _) (appOne .rightCode
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))
  simpa only [A,lower,expression,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def readOk (i : Term n) (h : Proof Δ (lower w (.unary .succ d))) :
    Proof Δ (expression w (.binary read i d)) :=
  by
  let xs := Scan.slots i d
  have e := wrapAt 1 (wrapAt 1 (wrapAt (program .leftCode)
    (pairAt (Proof.refl (Δ := Δ) (.app path xs)) (constantAt 0 xs))))
  exact moveExpr e (appOne .leftCode ((pathOk w d i).impElim h))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode