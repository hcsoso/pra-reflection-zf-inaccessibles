import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupValid
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

def has (x c : Term n) := Pattern.form (direct (Scan.slots x c)) (present (.var 1) (.var 0))
def minus (x : Term n) := Pattern.expr (Scan.slots x x) (tagTerm 8 (.var 0))
def joint (x y : Term n) := Pattern.expr (Scan.slots x y) (joinCode 9 (.var 0) (.var 1))
def denied (x c : Term n) := GroupCode.operation GroupCode.deny x c x c
def added (x c : Term n) := GroupCode.operation BookCode.context x c x c
def fits (x d : Term n) := Pattern.form (direct (Scan.slots x d))
  (ObjectWalk.DiagonalRead.accepts (.var 1) (.var 0))

theorem hasEq (v : Fin m → Term n) (a b : Term m) :
    has (Pattern.expr v a) (Pattern.expr v b) = Pattern.form (direct v) (present b a) := by
  let z := Scan.slots (Pattern.expr v a) (Pattern.expr v b)
  change equals (Pattern.expr z (.binary .contextMember (.var 1) (.var 0))) (Pattern.expr z .one) = _
  unfold z
  rw [exprPair,exprPair,Term.subst_one,Term.subst_binary]
  rfl

theorem fitsEq (v : Fin m → Term n) (a b : Term m) :
    fits (Pattern.expr v a) (Pattern.expr v b) =
      Pattern.form (direct v) (ObjectWalk.DiagonalRead.accepts b a) := by
  let z := Scan.slots (Pattern.expr v a) (Pattern.expr v b)
  change equals (Pattern.expr z (.binary ObjectWalk.DiagonalRead.widthTest (.var 1) (.var 0)))
    (Pattern.expr z .one) = _
  unfold z
  rw [exprPair,exprPair,Term.subst_one,Term.subst_binary]
  rfl

theorem minusEq (v : Fin m → Term n) (a : Term m) :
    minus (Pattern.expr v a) = Pattern.expr v (tagTerm 8 a) := by
  unfold minus
  rw [exprPair]
  simp only [tagTerm,Term.subst_binary,Pattern.substNum]
  rfl

theorem jointEq (v : Fin m → Term n) (a b : Term m) :
    joint (Pattern.expr v a) (Pattern.expr v b) = Pattern.expr v (joinCode 9 a b) := by
  unfold joint
  rw [exprPair]
  simp only [joinCode,tagTerm,Term.subst_binary,Pattern.substNum]
  rfl

theorem onFour (v : Fin m → Term n) (a b c d : Term m) (x : Term 4) :
    Pattern.expr (four (Pattern.expr v a) (Pattern.expr v b) (Pattern.expr v c) (Pattern.expr v d)) x =
      Pattern.expr v (x.subst (four a b c d)) := by
  rw [plugged]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i <;> rfl

theorem deniedEq (v : Fin m → Term n) (a b : Term m) :
    denied (Pattern.expr v a) (Pattern.expr v b) = Pattern.expr v (deniedCtx a b) := by
  unfold denied GroupCode.operation
  rw [onFour]
  simp only [GroupCode.deny,deniedCtx,push,tagTerm,Term.subst_binary,Pattern.substNum]
  rfl

theorem addedEq (v : Fin m → Term n) (a b : Term m) :
    added (Pattern.expr v a) (Pattern.expr v b) = Pattern.expr v (push a b) := by
  unfold added GroupCode.operation
  rw [onFour]
  simp only [BookCode.context,push,Term.subst_binary]
  rfl

def jointCode (a b : Term n) : Proof Δ (.eq (GroupCode.join a b) (joint a b)) := by
  have e := SeedDenotation.numeralEq (Δ := Δ) 9
  exact (Groups.joinEq a b).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _)))))

def moveHas (e : Proof Δ (.eq a b)) (f : Proof Δ (.eq c d)) :
    Proof Δ (.eq (has a c) (has b d)) :=
  Carry.formMove (v := Scan.slots a c) (z := Scan.slots b d)
    (fun i => Fin.cases e (Fin.cases f (fun u => Fin.elim0 u)) i) _

def moveMinus (e : Proof Δ (.eq a b)) : Proof Δ (.eq (minus a) (minus b)) :=
  Carry.exprMove (v := Scan.slots a a) (z := Scan.slots b b)
    (fun i => Fin.cases e (Fin.cases e (fun u => Fin.elim0 u)) i) _

def moveFits (e : Proof Δ (.eq a b)) (f : Proof Δ (.eq c d)) :
    Proof Δ (.eq (fits a c) (fits b d)) :=
  Carry.formMove (v := Scan.slots a c) (z := Scan.slots b d)
    (fun i => Fin.cases e (Fin.cases f (fun u => Fin.elim0 u)) i) _

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
