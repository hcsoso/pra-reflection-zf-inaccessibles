import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterContext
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

namespace Lookup
open Evaluation (Ready good start val)
open Safe (hit)
open Indexed (fetch W)
open TupleCode (rest)
open Sequence (headEq restEq)
variable {x y z a b c d w g : Term n}
set_option maxHeartbeats 170000

def different : Program 2 := Test.code (Formula.eq (.var 0) (.var 1)).neg
def occurs (xs t y : Term n) := (Route.all different xs (pair y t)).neg
def unequal (h : Proof Δ (Formula.eq x y).neg) :
    Proof Δ (.eq (.binary different x y) .one) :=
  (Test.correct (slots x y) (A := (Formula.eq (.var 0) (.var 1)).neg) (.imp (.eq _ _) .falsum)).give h
def unequalAt (h : Proof Δ (.eq (.binary different x y) .one)) :
    Proof Δ (Formula.eq x y).neg :=
  (Test.correct (slots x y) (A := (Formula.eq (.var 0) (.var 1)).neg) (.imp (.eq _ _) .falsum)).take h

def params (m : Term n) := snd m
def key (m : Term n) := fst m
def input (m : Term n) := Formula.conj (start (params m))
  (.eq (Evaluation.node (params m)) (target (key m)))
def output (d z : Term n) := hit (index d (Evaluation.root z))
  (Evaluation.node z) (Evaluation.left z) (Evaluation.right z)
def checkedAt (d z q : Term n) :=
  checked q (Evaluation.width z) (Evaluation.ctx z) (output d z)
def ready (h : Proof Δ (Evaluation.good z)) :
    Ready Δ (Evaluation.width z) (Evaluation.ctx z) (Evaluation.node z) (Evaluation.left z) (Evaluation.right z) :=
  ⟨h.conjLeft,h.conjRight.conjLeft,h.conjRight.conjRight.conjLeft,h.conjRight.conjRight.conjRight.conjLeft⟩
def sym (h : Proof Δ (Evaluation.good z)) : Proof Δ (symbolOk (.numeral 3) (Evaluation.root z)) :=
  h.conjRight.conjRight.conjRight.conjRight

def firstNeed (d m : Term n) :=
  Formula.conj (input m) (.eq (key m) (Route.follow (TupleCode.first d) (val (params m))))
def headAt (d m : Term 2) :
    Row [firstNeed d m] (Evaluation.width (params m)) (Evaluation.ctx (params m))
      (output (cons (TupleCode.first d) (rest d)) (params m)) := by
  have h : Proof [firstNeed d m] (firstNeed d m) := .logical (.premise .zero)
  have a := h.conjLeft.conjLeft
  have g := a.conjLeft
  let k := Evaluation.run (ready g) (TupleCode.first d) (sym g)
    (t := val (params m)) ⟨_,a.conjRight⟩
  have e := (mapOne Target.numerals h.conjRight.symmEq).eqTrans h.conjLeft.conjRight.symmEq
  exact Positive.firstHit (ready g) (sym g) (rest d)
    (p := TupleCode.first d) (k.cast (Template.pairMove 1 (.refl _) e))
def head := headAt (.var 0) (.var 1)
def headCode (d m : Term n) := Term.binary head.programOf d m

def hitHead {m : Term n} (h : Proof Δ (input m))
    (e : Proof Δ (.eq (key m) (Route.follow p (val (params m))))) :
    Proof Δ (checkedAt (cons p t) (params m) (headCode (cons p t) m)) := by
  let d := cons p t
  let σ := slots d m
  have j : Proof Δ (.eq d (cons p t)) := .refl _
  have v : Proof Δ ((firstNeed (.var 0) (.var 1)).subst σ) := by
    simp only [firstNeed,TupleCode.first,input,Evaluation.start,Evaluation.good,checked,seq,expression,symbolOk,envOk,cons,Evaluation.eval,
      apply3,appCode,equals,Evaluation.width,Evaluation.ctx,Evaluation.node,Evaluation.left,
      Evaluation.right,Evaluation.root,val,Evaluation.base,params,key,fst,snd,Route.follow,
      SourceProgram.Checked.AllowanceRead.target,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
    exact .conjIntro h (e.eqTrans (mapTwo Route.travel (headEq j).symmEq (.refl _)))
  have r := head.runAt σ v
  simp only [Evaluation.width,Evaluation.ctx,output,Safe.Bundle.subHit,index,TupleCode.first,rest,params,Evaluation.node,Evaluation.left,Evaluation.right,Evaluation.root,fst,snd,cons,Term.subst_binary,Term.subst_unary,Term.subst] at r
  exact r.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (Safe.Bundle.mapHit (mapTwo PathCode.index (mapTwo .nodeCode (headEq j) (restEq j)) (.refl _))
      (.refl _) (.refl _) (.refl _))))

def tailNeed (t z q : Term n) := Formula.conj (Evaluation.good z) (checkedAt t z q)
def tailAt (p t z q : Term n) :
    Row [tailNeed t z q] (Evaluation.width z) (Evaluation.ctx z) (output (cons p t) z) := by
  have h : Proof [tailNeed t z q] (tailNeed t z q) := .logical (.premise .zero)
  have r := ready h.conjLeft
  have s := sym h.conjLeft
  let k := Safe.Bundle.liftRight r.ctx (SeedSymbols.offer p s) (SeedSymbols.index t s)
    r.node r.left r.right ⟨_,h.conjRight⟩
  exact k.cast (Safe.Bundle.mapHit (Positive.indexStep _ _ _).symmEq (.refl _) (.refl _) (.refl _))
def tail := tailAt (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
def tailCode (p t z q : Term n) := Term.app tail.programOf (Evaluation.args p t z q)
def hitTail (p : Term n) (h : Proof Δ (Evaluation.good z)) (k : Proof Δ (checkedAt t z q)) :
    Proof Δ (checkedAt (cons p t) z (tailCode p t z q)) := by
  let σ := Evaluation.args p t z q
  have v : Proof Δ ((tailNeed (.var 1) (.var 2) (.var 3)).subst σ) := by
    simp only [tailNeed,checkedAt,Evaluation.good,expression,envOk,symbolOk,checked,seq,Formula.subst,numberSubst,Term.subst_one,Evaluation.width,Evaluation.ctx,output,Safe.Bundle.subHit,index,Evaluation.node,Evaluation.left,Evaluation.right,Evaluation.root,fst,snd,cons,Term.subst_binary,Term.subst_unary,Term.subst]
    exact .conjIntro h k
  have r := tail.runAt σ v
  simp only [Evaluation.width,Evaluation.ctx,output,Safe.Bundle.subHit,index,Evaluation.node,Evaluation.left,Evaluation.right,Evaluation.root,fst,snd,cons,Term.subst_binary,Term.subst_unary,Term.subst] at r
  exact r
end Lookup
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer