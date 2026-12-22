import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupPass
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

open ObjectWalk.DiagonalRead (accepts)

def tip (a b c d : Term n) : Proof Δ (WidthScan.valid (TreeScan.terminal a b c) d) :=
  WidthScan.terminal (j := 4) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

def linkWidth (a b c t d : Term n) :
    Proof [] (.imp (accepts d b) (.imp (WidthScan.valid t d)
      (WidthScan.valid (Assemble.withTail a b c t) d))) :=
  .impIntro (.impIntro (WidthScan.cut (.logical (.premise (.succ .zero))) (tip _ _ _ _)
    (.logical (.premise .zero))))

def baseWidth (a b x c d : Term n) :
    Proof [] (.imp (accepts d (joinCode 9 b x)) (WidthScan.valid (GroupCode.base a b x c) d)) :=
  .impIntro (WidthScan.cut (.logical (.premise .zero)) (tip _ _ _ _) (tip _ _ _ _))

def cutWidth (a b l r d : Term n) :
    Proof [] (.imp (accepts d a) (.imp (WidthScan.valid l d) (.imp (WidthScan.valid r d)
      (WidthScan.valid (cutCell a b l r) d)))) :=
  .impIntro (.impIntro (.impIntro (WidthScan.cut (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

theorem opPick (f : Term 4 → Term 4 → Term 4 → Term 4 → Term 4)
    (a b c t d : Term n) (shift : Term 5)
    (h : (f (.var 0) (.var 1) (.var 2) (.var 3)).subst
      (four (.var (n := 5) 1) (.var 2) (.var 3) (.var 4)) =
      (show Term 5 from shift)) :
    GroupCode.operation f a b c t = Pattern.expr (Carry.data5 a b c t d) (shift) := by
  rw [← h,plugged]
  unfold GroupCode.operation
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun u => Fin.elim0 u)))) j <;> rfl

def okFive (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (ht : Proof Δ (expression w t)) (hd : Proof Δ (expression w d)) :
    ∀ j, Proof Δ (expression w (Carry.data5 a b c t d j)) :=
  Fin.cases hd (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases ht (fun j => Fin.elim0 j)))))

variable (env : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
  (hc : Proof Δ (expression w c)) (ht : Proof Δ (expression w t)) (hd : Proof Δ (expression w d))

include env ha hb hc ht hd in
def joinedWide (fit : Row Δ w g (fits b d)) (sub : Row Δ w g (wide t d)) :
    Row Δ w g (wide (joined a b c t) d) := by
  let v := Carry.data5 a b c t d
  let ok := okFive ha hb hc ht hd
  let law := linkWidth (.var (n := 5) 1) (.var 2) (.var 3) (.var 4) (.var 0)
  let u := liftTwo env ok law ((congrArg (Row Δ w g) (fitsEq v (.var 2) (.var 0))).mp fit)
    ((congrArg (Row Δ w g) (wideEq v (.var 4) (.var 0))).mp sub)
  unfold joined
  rw [opPick Assemble.withTail _ _ _ _ d (Assemble.withTail (.var 1) (.var 2) (.var 3) (.var 4)) (by
    simp only [Assemble.withTail,TreeScan.terminal,clashCell,deniedCtx,joinCode,cutCell,Stock.cellTerm,
      push,tagTerm,Term.subst_binary,Term.subst_zero,Pattern.substNum]
    rfl)]
  exact (congrArg (Row Δ w g) (wideEq v _ (.var 0))).mpr u

include env ha hb hc ht hd in
def cutWide (fit : Row Δ w g (fits a d)) (left : Row Δ w g (wide c d)) (right : Row Δ w g (wide t d)) :
    Row Δ w g (wide (GroupCode.operation cutCell a b c t) d) := by
  let v := Carry.data5 a b c t d
  let ok := okFive ha hb hc ht hd
  let law := cutWidth (.var (n := 5) 1) (.var 2) (.var 3) (.var 4) (.var 0)
  let u := liftThree env ok law ((congrArg (Row Δ w g) (fitsEq v (.var 1) (.var 0))).mp fit)
    ((congrArg (Row Δ w g) (wideEq v (.var 3) (.var 0))).mp left)
    ((congrArg (Row Δ w g) (wideEq v (.var 4) (.var 0))).mp right)
  rw [opPick cutCell _ _ _ _ d (cutCell (.var 1) (.var 2) (.var 3) (.var 4)) (by
    simp only [cutCell,Stock.cellTerm,tagTerm,Term.subst_binary,Pattern.substNum]
    rfl)]
  exact (congrArg (Row Δ w g) (wideEq v _ (.var 0))).mpr u

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
