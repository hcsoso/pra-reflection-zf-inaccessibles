import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupReduce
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

namespace Sweep
open ObjectWalk.DiagonalRead (accepts)

def liftProof {P : Formula n} (h : Proof Δ P) :
    Proof (Δ.map Formula.weaken) (P.subst (fun j => Term.var j.succ)) := by
  have e : Formula.subst (Term.var ∘ Fin.succ : Fin n → Term (n+1)) = Formula.weaken := by
    funext C
    rw [← Formula.subst_rename,Formula.subst_var]
    rfl
  have r := PRA.Specialize.proof (Term.var ∘ Fin.succ) h
  unfold PRA.Specialize.ctx at r
  rw [e] at r
  exact (congrArg (Proof (Δ.map Formula.weaken)) (congrFun e P)).mpr r

def liftEnv (env : Proof Δ (envOk (.unary .succ d) g)) :
    Proof (Δ.map Formula.weaken) (envOk (.unary .succ (rise d)) (rise g)) := by
  have h := liftProof env
  simp only [envOk,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,into] at h
  exact h

def liftReady (ready : Proof Δ (Sequence.prepared d b c)) :
    Proof (Δ.map Formula.weaken) (Sequence.prepared (rise d) (rise b) (rise c)) := by
  have r := liftProof ready
  simp only [Sequence.prepared,expression,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,into] at r
  exact r

def liftWidth (r : Row Δ (.unary .succ d) g (fits (.binary rows d b) (number (.unary .succ d)))) :
    Row (Δ.map Formula.weaken) (.unary .succ (rise d)) (rise g)
      (fits (.binary rows (rise d) (rise b)) (number (.unary .succ (rise d)))) := by
  have h := liftProof r.check
  simp only [Assembly.checked,seq,cons,subFits,number,Formula.subst,Term.subst_binary,Term.subst_unary,into] at h
  exact ⟨_,h⟩

def underRow (P : Formula n) (r : Row Δ w g a) : Row (P :: Δ) w g a :=
  ⟨_,PRA.under _ r.check⟩

def allWidths (env : Proof Δ (envOk (.unary .succ d) g)) (ready : Proof Δ (Sequence.prepared d b c))
    (r : Row Δ (.unary .succ d) g (fits (.binary rows d b) (number (.unary .succ d)))) :
    feed false Δ g d b c := by
  let H := Internal.lower (rise d) (.unary .succ (.var 0))
  have lt : Proof (H :: Δ.map Formula.weaken) H := assumeEq
  exact reduceAt (PRA.under H (liftEnv env)) (PRA.under H (liftReady ready)) (withinPrev lt)
    (underRow H (liftWidth r))

def initialHits (Δ : List (Formula n)) (g d c : Term n) :=
  Row (Internal.lower (rise d) (.unary .succ (.var 0)) :: Δ.map Formula.weaken)
    (.unary .succ (rise d)) (rise g) (has (.unary GroupCode.argP (.var 0)) (rise c))

def allHits (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Sequence.prepared d b (denied (.binary rows d b) c)))
    (hc : Proof Δ (expression (.unary .succ d) c)) (r : initialHits Δ g d c) :
    feed true Δ g d b (denied (.binary rows d b) c) := by
  let H := Internal.lower (rise d) (.unary .succ (.var 0))
  have lt : Proof (H :: Δ.map Formula.weaken) H := assumeEq
  let e := PRA.under H (liftEnv env)
  let z := PRA.under H (liftReady ready)
  have k := liftProof hc
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,into] at k
  have a := Groups.argOk (incBound lt)
  have b₀ := ((Groups.prove _ _ _).impElim z.conjLeft).impElim (withinSelf _)
  let r₀ := extend e a b₀ (PRA.under H k) r
  have eq : rise (denied (.binary rows d b) c) = denied (.binary rows (rise d) (rise b)) (rise c) := by
    rw [← into,denied,subOp,Term.subst_binary,into,into,into]
    rfl
  rw [eq] at z
  unfold feed supply
  rw [eq]
  exact propagate e z a (withinOf ((addComm _ _).eqTrans lt)) r₀

def pairWidth (env : Proof Δ (envOk (.unary .succ d) g))
    (ha : Proof Δ (expression (.unary .succ d) a)) (hb : Proof Δ (expression (.unary .succ d) b))
    (ready : Proof Δ (Sequence.prepared d (GroupCode.join a b) c))
    (r : Row Δ (.unary .succ d) g (fits (.binary rows d (GroupCode.join a b)) (number (.unary .succ d)))) :
    Row Δ (.unary .succ d) g (fits b (number (.unary .succ d))) := by
  let u := reduceAt env ready (i := .zero) (withinOf (zeroAdd d)) r
  have e := (recBase (Δ := Δ) (GroupCode.join a b) (.proj 0) (GroupCode.step GroupCode.argP GroupCode.joinP)).eqTrans
    (.equation (.proj 0 _))
  exact peelAt env ha hb (numeralOk _ _) (u.cast (moveFits e (.refl _)))

end Sweep
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
