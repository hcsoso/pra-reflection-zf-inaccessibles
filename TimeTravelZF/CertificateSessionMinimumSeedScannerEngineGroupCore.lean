import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupWidth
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

def moveJoint (e : Proof Δ (.eq a b)) (f : Proof Δ (.eq c d)) :
    Proof Δ (.eq (joint a c) (joint b d)) :=
  Carry.exprMove (v := Scan.slots a c) (z := Scan.slots b d)
    (fun i => Fin.cases e (Fin.cases f (fun u => Fin.elim0 u)) i) _

def endWide (env : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hx : Proof Δ (expression w x)) (hc : Proof Δ (expression w c)) (hd : Proof Δ (expression w d))
    (fit : Row Δ w g (fits (GroupCode.join b x) d)) :
    Row Δ w g (wide (GroupCode.operation GroupCode.base a b x c) d) := by
  let v := Carry.data5 a b x c d
  let ok := okFive ha hb hx hc hd
  let law := baseWidth (.var (n := 5) 1) (.var 2) (.var 3) (.var 4) (.var 0)
  have e : fits (joint b x) d =
      Pattern.form (direct v) (ObjectWalk.DiagonalRead.accepts (.var 0) (joinCode 9 (.var 2) (.var 3))) := by
    change fits (joint (Pattern.expr v (.var 2)) (Pattern.expr v (.var 3))) (Pattern.expr v (.var 0)) = _
    rw [jointEq,fitsEq]
  let u := via env ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)
    ((congrArg (Row Δ w g) e).mp (fit.cast (moveFits (jointCode b x) (.refl _))))
  rw [opPick GroupCode.base _ _ _ _ d (GroupCode.base (.var 1) (.var 2) (.var 3) (.var 4)) (by
    simp only [GroupCode.base,Assemble.withTail,TreeScan.terminal,clashCell,deniedCtx,joinCode,
      cutCell,Stock.cellTerm,push,tagTerm,Term.subst_binary,Term.subst_zero,Pattern.substNum]
    rfl)]
  exact (congrArg (Row Δ w g) (wideEq v _ (.var 0))).mpr u

variable (env : Proof Γ (envOk W G)) (sym : Proof Γ (symbolOk (.numeral 3) U))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B))
    (hx : Proof Γ (expression W X)) (hc : Proof Γ (expression W C))

include env sym ha hb hx hc in
def endRead (l : Row Γ W G (has A C)) (r : Row Γ W G (has B C)) (m : Row Γ W G (has X C))
    (no : Row Γ W G (has (minus (GroupCode.join A (GroupCode.join B X))) C)) :
    Row Γ W G (Carry.read U (GroupCode.operation GroupCode.base A B X C) C) := by
  let v := four A B X C
  let ok := fourOk ha hb hx hc
  have e : has (minus (joint A (joint B X))) C =
      neg v (joinCode 9 (.var 0) (joinCode 9 (.var 1) (.var 2))) (.var 3) := by
    change has (minus (joint (Pattern.expr v (.var 0)) (joint (Pattern.expr v (.var 1))
      (Pattern.expr v (.var 2))))) (Pattern.expr v (.var 3)) = _
    rw [jointEq,jointEq,minusEq,hasEq]
    rfl
  let z := no.cast (moveHas (moveMinus ((jointCode A _).eqTrans
    (moveJoint (.refl A) (jointCode B X)))) (.refl C))
  exact base env sym ok (.var 0) (.var 1) (.var 2) (.var 3)
    ((congrArg (Row Γ W G) (hasEq v (.var 0) (.var 3))).mp l)
    ((congrArg (Row Γ W G) (hasEq v (.var 1) (.var 3))).mp r)
    ((congrArg (Row Γ W G) (hasEq v (.var 2) (.var 3))).mp m)
    ((congrArg (Row Γ W G) e).mp z)

include env sym ha hb hx hc in
def cutRead (l : Row Γ W G (Carry.read U X (added A B)))
    (r : Row Γ W G (Carry.read U C (denied A B))) :
    Row Γ W G (Carry.read U (GroupCode.operation cutCell A B X C) B) := by
  let v := four A B X C
  let ok := fourOk ha hb hx hc
  have el : added A B = Pattern.expr v (push (.var 0) (.var 1)) := addedEq v (.var 0) (.var 1)
  have er : denied A B = Pattern.expr v (deniedCtx (.var 0) (.var 1)) := deniedEq v (.var 0) (.var 1)
  rw [el] at l
  rw [er] at r
  exact Layers.cut env sym ok (.var 0) (.var 1) (.var 2) (.var 3) l r

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
