import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainNineGeneral
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationNumeric
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 450000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Numerics
namespace Eval
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G X Y Z A B C U V : Term 2}
set_option pp.maxSteps 120

open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (Ready)
open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (applyZero)
open SourceProgram.Checked (run runOk)
open RootCut (four)
open Safe (probe probeOk)
open Links (added denied cutRead)
open Carry (read wide number)

open Dynamic.Session.PhysicalLaunch.NumberSite
open TreeScan.Travel.Agreement
open TreeScan.Travel.Inputs
open Transfer
open Script.Scan (tl hd)
open TreeScan.Travel (mem memTail memHead)
open Links (minus has)
open Fabric.Agree.Rule (applyAt)
open DynamicSite (Bound wide safe)
open DynamicSite.Callback (production localSlot localGood boundAt)
variable {s t : DynamicSite} {i j k : Nat} {d : Term n}
variable {D N I F : Term 2}



variable {w c e f τ l : Term n}

open PathFold.Packed
open Quote (Link)
variable {T : Slot n}


def scalarRule (gt : 3 < S.arity) (t : Term 1) :
    Procedure S [] (.eq (.ternary (Fabric.scalar t) (.var (n := 1) 0) .zero .zero) t) := by
  let σ := TreeScan.input (.var (n := 1) 0) .zero .zero
  have h := ArithmeticRow.eqTrans (Δ := [])
    (ArithmeticRow.unaryApp (Test.term t) (ArithmeticRow.project σ 0))
    (ArithmeticRow.evaluate (by decide) (Fin.cases (.var (n := 1) 0) Fin.elim0) t)
  have e : (Fin.cases (.var (n := 1) 0) Fin.elim0 : Fin 1 → Term 1) = Term.var := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [e,Term.subst_var] at h
  exact .small gt h

def scalarAt (gt : 3 < S.arity) (ok : S.Good Γ) (env : Proof Γ (envOk W G))
    (hx : Proof Γ (expression W X)) (t : Term 1) :
    Row Γ W G (equals (applyAt (S.code (Fabric.scalar t)) X) (S.expr (fun _ => X) t)) := by
  let v := fun _ : Fin 1 => X
  exact (scalarRule gt t).run ok (directValid (xs := v) (fun _ => hx)) (ClaimCode.Path.fromEnv env)

def known (T : Slot n) (w g x : Term n) := Formula.conj (envOk w g) (.conj (expression w x)
  (.conj (symbolOk (.numeral 3) (T.symbols 0))
  (.conj (symbolOk (.numeral 3) (T.symbols 1))
  (.conj (symbolOk (.numeral 3) (T.symbols 2))
  (.conj (symbolOk (.numeral 3) (T.symbols 3))
  (.conj (symbolOk (.numeral 3) (T.symbols 4))
  (symbolOk (.numeral 3) (T.symbols 5))))))))

def Closed (T : Slot n) := ∀ i, T.symbols (i+5) = T.symbols 5

theorem subKnown (σ : Fin n → Term m) : (known T w g x).subst σ =
    known (Rename.slot σ T) (w.subst σ) (g.subst σ) (x.subst σ) := by
  simp only [known,envOk,symbolOk,expression,Formula.subst,Term.subst_binary,Term.subst_one,Pattern.substNum]
  rfl

def slotsValid (closed : Closed T) (r : Proof Δ (known T w g x)) : T.Good Δ := by
  let p := r.conjRight.conjRight
  intro i
  match i with
  | 0 => exact p.conjLeft
  | 1 => exact p.conjRight.conjLeft
  | 2 => exact p.conjRight.conjRight.conjLeft
  | 3 => exact p.conjRight.conjRight.conjRight.conjLeft
  | 4 => exact p.conjRight.conjRight.conjRight.conjRight.conjLeft
  | j+5 => rw [closed j]; exact p.conjRight.conjRight.conjRight.conjRight.conjRight

def scalar (gt : 3 < T.arity) (closed : Closed T) (ok : T.Good Δ) (env : Proof Δ (envOk w g))
    (hx : Proof Δ (expression w x)) (t : Term 1) :
    Link Δ w g (applyAt (T.code (Fabric.scalar t)) x) (T.expr (fun _ => x) t) := by
  let τ := fun _ : Fin 1 => x
  have p : Proof Δ (known T w g x) :=
    .conjIntro env (.conjIntro hx (.conjIntro (ok 0) (.conjIntro (ok 1) (.conjIntro (ok 2) (.conjIntro (ok 3) (.conjIntro (ok 4) (ok 5)))))))
  refine ⟨T.exprOk ok τ (fun _ => hx) (.ternary (Fabric.scalar t) (.var 0) .zero .zero),
    T.exprOk ok τ (fun _ => hx) t,?_⟩
  refine Carry.general (C := known T w g x)
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))))))) _ _ _ ?_ p
  let ρ := Carry.input n
  let U := Rename.slot ρ T
  have c : Closed U := fun j => congrArg (Term.subst ρ) (closed j)
  rw [subKnown]
  let H := known U (w.subst ρ) (g.subst ρ) (x.subst ρ)
  have u : Proof [H] H := .logical (.premise .zero)
  have l := scalarAt (S := U) gt (slotsValid c u) u.conjLeft u.conjRight.conjLeft t
  simp only [equals,applyAt,appCode,cons,Term.subst_binary,Term.subst_zero,Term.subst_one,
    Pattern.substNum,Pattern.substExpr,Rename.subCode,Rename.subExpr]
  exact l

end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
