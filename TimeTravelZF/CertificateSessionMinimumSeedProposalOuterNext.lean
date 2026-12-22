import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterTurn
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)

namespace Evaluation
variable {a b c w g x y z : Term n}
open Indexed (fetch W)

def width (z : Term n) := fst (fst (fst z))
def ctx (z : Term n) := snd (fst (fst z))
def node (z : Term n) := fst (snd (fst z))
def left (z : Term n) := snd (snd (fst z))
def right (z : Term n) := fst (fst (snd z))
def root (z : Term n) := snd (fst (snd z))
def val (z : Term n) := fst (snd (snd z))
def base (z : Term n) := snd (snd (snd z))

def good (z : Term n) :=
  Formula.conj (envOk (width z) (ctx z))
    (.conj (expression (width z) (node z)) (.conj (expression (width z) (left z))
      (.conj (expression (width z) (right z)) (symbolOk (.numeral 3) (root z)))))
def out (p z : Term n) :=
  eval (.binary PathCode.travel p (root z)) (node z) (left z) (right z) (Route.follow p (val z))
def need (p z q : Term n) := Formula.conj (good z) (checked q (width z) (ctx z) (out p z))
def args (d p z q : Term n) : Fin 4 → Term n :=
  Fin.cases d (Fin.cases p (Fin.cases z (Fin.cases q Fin.elim0)))

def nextRow (d p z q : Term n) :
    Row [need p z q] (width z) (ctx z) (out (cons d p) z) := by
  have h : Proof [need p z q] (need p z q) := .logical (.premise .zero)
  have v := h.conjLeft
  have r : Ready [need p z q] (width z) (ctx z) (node z) (left z) (right z) :=
    ⟨v.conjLeft,v.conjRight.conjLeft,v.conjRight.conjRight.conjLeft,
      v.conjRight.conjRight.conjRight.conjLeft⟩
  have ok := SeedSymbols.travel p v.conjRight.conjRight.conjRight.conjRight
  let k := turn r d ok (t := Route.follow p (val z)) ⟨q,h.conjRight⟩
  exact k.cast (move _ _ _ (travelPart _ _ _).symmEq (Route.part _ _ _).symmEq)

def template := nextRow (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)

def execute (d : Term n) (h : Proof Δ (need p z q)) :
    Proof Δ (checked (.app template.programOf (args d p z q)) (width z) (ctx z)
      (out (cons d p) z)) := by
  let σ := args d p z q
  have k : Proof Δ ((need (.var 1) (.var 2) (.var 3)).subst σ) := by
    simp only [need,good,checked,seq,expression,symbolOk,envOk,cons,out,eval,apply3,appCode,equals,
      width,ctx,node,left,right,root,val,fst,snd,Route.follow,SourceProgram.Checked.AllowanceRead.target,
      Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      numberSubst,Term.subst]
    exact h
  have r := template.runAt σ k
  simp only [out,eval,apply3,appCode,equals,cons,width,ctx,node,left,right,root,val,fst,snd,
    Route.follow,SourceProgram.Checked.AllowanceRead.target,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,numberSubst,Term.subst] at r
  exact r
end Evaluation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer