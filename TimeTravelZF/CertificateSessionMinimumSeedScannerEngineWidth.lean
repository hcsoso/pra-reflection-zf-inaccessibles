import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineBindAll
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

variable {k : Nat} {v z : Fin m → Term n}

def exprMove (e : Vector.Equal Δ v z) (t : Term m) :
    Proof Δ (.eq (Pattern.expr v t) (Pattern.expr z t)) := by
  have h := e.term (Pattern.expr Term.var t)
  simp only [Pattern.substExpr,Term.subst] at h
  exact h

def formMove (e : Vector.Equal Δ v z) (t : Formula m) :
    Proof Δ (.eq (Pattern.form (direct v) t) (Pattern.form (direct z) t)) := by
  have h := e.term (Pattern.form (direct Term.var) t)
  simp only [Rename.plain,Term.subst] at h
  exact h

def equalFour {j l r s : Term n} (a₁ : Proof Δ (.eq a j)) (b₁ : Proof Δ (.eq b l))
    (c₁ : Proof Δ (.eq c r)) (d₁ : Proof Δ (.eq d s)) :
    Vector.Equal Δ (four a b c d) (four j l r s) :=
  fun i => Fin.cases a₁ (Fin.cases b₁ (Fin.cases c₁ (Fin.cases d₁ (fun u => Fin.elim0 u)))) i

def wide (a d : Term n) :=
  Pattern.form (direct (Scan.slots a d)) (WidthScan.valid (.var 0) (.var 1))

def moveWide (e : Proof Δ (.eq a b)) (f : Proof Δ (.eq c d)) :
    Proof Δ (.eq (wide a c) (wide b d)) :=
  formMove (v := Scan.slots a c) (z := Scan.slots b d)
    (fun i => Fin.cases e (Fin.cases f (fun u => Fin.elim0 u)) i) _

theorem slotsSub (σ : Fin n → Term k) :
    (fun i => (Scan.slots a b i).subst σ) = Scan.slots (a.subst σ) (b.subst σ) := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i <;> rfl

theorem subWide (σ : Fin n → Term k) :
    (wide a d).subst σ = wide (a.subst σ) (d.subst σ) := by
  rw [wide,Rename.plain,slotsSub]
  rfl

theorem exprPair (v : Fin m → Term n) (a b : Term m) (x : Term 2) :
    Pattern.expr (Scan.slots (Pattern.expr v a) (Pattern.expr v b)) x =
      Pattern.expr v (x.subst (Scan.slots a b)) := by
  rw [plugged]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i <;> rfl

open TreeScan.Travel (pair plus)
theorem wideEq (v : Fin m → Term n) (a b : Term m) :
    wide (Pattern.expr v a) (Pattern.expr v b) = Pattern.form (direct v) (WidthScan.valid a b) := by
  let f := WidthScan.run WidthScan.rule (.var (n := 2) 0) (.var 1)
  let z := Scan.slots (Pattern.expr v a) (Pattern.expr v b)
  change equals (Pattern.expr z f) (Pattern.expr z .one) = _
  unfold z
  rw [exprPair,exprPair,Term.subst_one]
  simp only [f,WidthScan.run,WidthScan.key,WidthScan.reserve,pair,plus,Term.subst_unary,Term.subst_binary]
  rfl

def number (i : Term n) := Term.unary Target.numerals i
def upOne (a : Term n) := Pattern.expr (fun _ : Fin 1 => a) (.unary .succ (.var 0))
def numberSucc (i : Term n) : Proof Δ (.eq (number (.unary .succ i)) (upOne (number i))) := by
  let xs := Scan.slots i (number i)
  have p : Proof Δ (.eq (.app (.proj 1) xs) (number i)) := .equation (.proj 1 xs)
  have e := wrapAt 1 (wrapAt 1 (wrapAt (Arithmetic.Certificate.program .succ) (pairAt p (constantAt 0 xs))))
  exact (iterStep _ _ i).eqTrans e

def numberOne : Proof (n := n) Δ (.eq (number .one) (Bundle.one n)) := by
  have e : Proof (n := n) Δ (.eq (number .zero) (.numeral Base.Equations.literal)) := iterBase _ _
  exact (numberSucc .zero).eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (e.eqTrans (AnswerCode.exprEq (.zero (n := 0)))) (.refl _)))))

end Carry
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
