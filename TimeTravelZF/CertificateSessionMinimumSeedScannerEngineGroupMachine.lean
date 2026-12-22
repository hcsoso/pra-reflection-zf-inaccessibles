import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupWind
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

open TupleCode (first rest stack run)
open GroupCode (rows down)
open Groups (state before backAt returning)
open Carry (exprMove equalFour)
variable {q : Term n}

open TreeScan.Travel.Inputs.Test (termEq)
variable {k : Nat}

def args (i s g u d b c t p q : Term n) : Fin 11 → Term n :=
  Fin.cases i (Fin.cases s (Fin.cases s (Fin.cases g (Fin.cases u (Fin.cases d
    (Fin.cases b (four c t p q)))))))

def skip (n : Nat) : Fin (n+1) → Term (n+2) :=
  Fin.cases (.var 0) (fun j => .var j.succ.succ)

def extra (y : Term (n+1)) : Fin (n+2) → Term (n+1) :=
  Fin.cases (.var 0) (Fin.cases y (fun j => .var j.succ))

theorem passSkip (y e : Term (n+1)) : (e.subst (skip n)).subst (extra y) = e := by
  rw [termComp]
  have h : (fun j => (skip n j).subst (extra y)) = Term.var := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [h,Term.subst_var]

theorem into (x : Term n) : x.subst (fun j => Term.var j.succ) = rise x := by
  have e := Term.subst_rename x Fin.succ (Term.var (n := n+1))
  rw [Term.subst_var] at e
  exact e.symm

theorem passExtra (y : Term (n+1)) (x : Term n) :
    (rise (rise x)).subst (extra y) = rise x := by
  rw [rise,rise,Term.subst_rename,Term.subst_rename]
  exact into x

variable (scan : Bool)
def programStep (g u d b c t p : Term n) (e : Term (n+1)) :=
  Term.app (rule scan).programOf (args (.var 0) (.var 1) (rise (rise g)) (rise (rise u))
    (rise (rise d)) (rise (rise b)) (rise (rise c)) (rise (rise t)) (rise (rise p)) (e.subst (skip n)))

theorem stepExtra (y e : Term (n+1)) :
    (programStep scan g u d b c t p e).subst (extra y) =
      Term.app (rule scan).programOf (args (.var 0) y (rise g) (rise u)
        (rise d) (rise b) (rise c) (rise t) (rise p) e) := by
  unfold programStep
  rw [Term.subst]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (fun a => Fin.elim0 a))))))))))) i
  · rfl
  · rfl
  · rfl
  · exact passExtra y g
  · exact passExtra y u
  · exact passExtra y d
  · exact passExtra y b
  · exact passExtra y c
  · exact passExtra y t
  · exact passExtra y p
  · exact passSkip y e

def machine (s g u d b c t p : Term n) (e : Term (n+1)) :=
  Program.recNat (Test.term s) (Test.term (programStep scan g u d b c t p e))

def runAt (R : Program (k+1)) (v : Fin k → Term n) (i : Term n) :=
  Term.app R (Fin.cases i v)

variable {s : Term n} {e : Term (n+1)}
def runZero : Proof Δ (.eq (runAt (machine scan s g u d b c t p e) Term.var .zero) s) := by
  have h := termEq (Δ := Δ) Term.var s
  rw [Term.subst_var] at h
  exact (Proof.equation (.recZero (Test.term s) _ Term.var)).eqTrans h

def runNext {Ω : List (Formula (n+1))} :
    let R := machine scan s g u d b c t p e
    let y := runAt R (fun i => Term.var i.succ) (.var 0)
    Proof Ω (.eq (runAt R (fun i => Term.var i.succ) (.unary .succ (.var 0)))
      (.app (rule scan).programOf (args (.var 0) y (rise g) (rise u) (rise d) (rise b)
        (rise c) (rise t) (rise p) e))) := by
  intro R y
  have h := termEq (Δ := Ω) (extra y) (programStep scan g u d b c t p e)
  rw [stepExtra] at h
  exact (Proof.equation (.recSucc (Test.term s) _ (fun j => Term.var j.succ) (.var 0))).eqTrans h

theorem subRun {R : Program (k+1)} {v : Fin k → Term n} (σ : Fin n → Term m) :
    (runAt R v i).subst σ = runAt R (fun j => (v j).subst σ) (i.subst σ) := by
  unfold runAt
  rw [Term.subst]
  congr 1
  funext j
  refine Fin.cases ?_ (fun u => ?_) j <;> rfl

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
