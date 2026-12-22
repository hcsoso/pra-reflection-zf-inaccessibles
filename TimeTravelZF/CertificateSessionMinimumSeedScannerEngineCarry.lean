import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineBind
import TimeTravelZF.CertificatePackedProject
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
namespace Carry
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

def input (m : Nat) := Vector.read (.var (n := 2) 0) m
def supply (v : Fin m → Term n) := Scan.slots (Vector.pack v) .zero

theorem recover (v : Fin m → Term n) : (fun i => (input m i).subst (supply v)) = Vector.read (Vector.pack v) m :=
  Vector.subRead (.var 0) _ _

/-- Invoke a two-variable certificate in an arbitrary finite context.
The proof term is a single binary call on the coded argument vector. -/
def invoke {C : Formula m} (free : QuantifierFree C) (s t u : Term m)
    (r : Row [C.subst (input m)] (s.subst (input m)) (t.subst (input m)) (u.subst (input m)))
    (v : Fin m → Term n) (h : Proof Δ (C.subst v)) :
    Row Δ (s.subst v) (t.subst v) (u.subst v) := by
  have eq := Vector.unpack (Δ := Δ) v
  have p : Proof Δ ((C.subst (input m)).subst (supply v)) := by
    rw [formulaComp,recover]
    exact eq.symm.formula free h
  have done := r.runAt (supply v) p
  rw [termComp,termComp,termComp,recover] at done
  exact ⟨_,done.eqTrans (mapTwo .nodeCode (eq.term s) (mapTwo .nodeCode (eq.term t) (eq.term u)))⟩

open ScannerCode
theorem subEither (a b : Term n) (σ : Fin n → Term m) :
    (PathCode.either 3 a b).subst σ = PathCode.either 3 (a.subst σ) (b.subst σ) := by
  simp only [PathCode.either,PathCode.guard,PathCode.branch,PathCode.binary,GateCode.threeArgs,
    GateCode.app,cons,Term.subst_binary,numberSubst]

theorem subList (a : Term n) (bs : List Book) (σ : Fin n → Term m) :
    (includeBooks a bs).subst σ = includeBooks (a.subst σ) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [includeBooks,subEither,ih,fixedP,numberSubst]; rfl

theorem subScanner (a : Term n) (σ : Fin n → Term m) :
    (ScannerCode.scanner a).subst σ = ScannerCode.scanner (a.subst σ) := by
  simp only [ScannerCode.scanner,subList,literals,basics,subEither,fixedP,numberSubst]

theorem subPass (a : Term n) (σ : Fin n → Term m) :
    (ScannerCode.pass a).subst σ = ScannerCode.pass (a.subst σ) := by
  simp only [ScannerCode.pass,PathCode.branch,GateCode.threeArgs,GateCode.app,fixedP,cons,Term.subst_binary,
    numberSubst]

theorem subScan (a : Term n) (σ : Fin n → Term m) :
    (ScannerCode.scan a).subst σ = ScannerCode.scan (a.subst σ) := by
  simp only [ScannerCode.scan,ScannerCode.recurse,ScannerCode.node,PathCode.binary,GateCode.app,
    fixedP,cons,Term.subst_binary,subPass,numberSubst]

def read (u a b : Term n) :=
  equals (appCode (.numeral 2) (ScanTable.Bridge.checkWord (ScannerCode.scanner u))
    (cons a (cons b .zero))) (Bundle.one n)

theorem subRead (u a b : Term n) (σ : Fin n → Term m) :
    (read u a b).subst σ = read (u.subst σ) (a.subst σ) (b.subst σ) := by
  simp only [read,equals,appCode,ScanTable.Bridge.checkWord,PathCode.unary,GateCode.threeArgs,
    GateCode.app,fixedP,cons,Term.subst_binary,Term.subst_zero,Term.subst_one,subScan,subScanner,numberSubst,Bundle.subOne]

end Carry
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
