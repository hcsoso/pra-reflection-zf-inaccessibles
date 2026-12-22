import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterRows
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

namespace Verify
open Indexed (W fetch)
open Quotation (arity payload children)
open Evaluation (raw quoted)
open SourceProgram.Checked (run ok runOk)
variable {a b c w g x y z : Term n}

def fresh (z : Term n) := envOk (fst z) (snd z)
def good (z x p : Term n) := data (fst z) (snd z) x p
def ready (z x p : Term n) := Formula.conj (fresh z) (good z x p)
def input (z x y p q : Term n) := Formula.conj (ready z x p) (good z y q)

def zeroT (z : Term n) := zeroRow (Δ := [fresh z]) (w := fst z) (g := snd z)
  (.logical (.premise .zero))

def oneT (z x p : Term n) :=
  let v : Proof [ready z x p] (ready z x p) := .logical (.premise .zero)
  incRow v.conjLeft v.conjRight

def gate (b : Bool) := if b then pairCode else nodeCode

def gateRaw (b : Bool) (x y : Term n) :
    Proof Δ (.eq (raw (join (gate b) x y)) (.binary (gate b) (raw x) (raw y))) := by
  cases b with
  | false => exact binary x y 0 _ .nodeCode nodeHead.2
  | true => exact binary x y 2 _ .pairCode pairHead.2

def twoT (b : Bool) (z x y p q : Term n) :=
  let v : Proof [input z x y p q] (input z x y p q) := .logical (.premise .zero)
  biRow v.conjLeft.conjLeft (gate b) v.conjLeft.conjRight v.conjRight (gateRaw b x y)

def baseT := zeroT (.var (n := 1) 0)
def incT := oneT (.var (n := 3) 0) (.var 1) (.var 2)
def biT (b : Bool) := twoT b (.var (n := 5) 0) (.var 1) (.var 2) (.var 3) (.var 4)

def vec (z x y p q : Term n) : Fin 5 → Term n :=
  Fin.cases z (Fin.cases x (Fin.cases y (Fin.cases p (Fin.cases q Fin.elim0))))

def baseAt (h : Proof Δ (fresh z)) :
    Proof Δ (good z nil (.app baseT.programOf (Loop.single z))) := by
  have f : Proof Δ ((fresh (.var 0)).subst (Loop.single z)) := by
    simp only [fresh,envOk,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
    exact h
  have r := baseT.runAt _ f
  simp only [fst,snd,equals,cons,SourceProgram.Checked.run,SourceProgram.Checked.args0,zeroCode,
    appCode,nil,SourceProgram.Checked.AllowanceRead.target,Evaluation.raw,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,numberSubst,Term.subst] at r
  exact .conjIntro (fixedSymbol (.zero 2)) r

def oneAt (h : Proof Δ (ready z x p)) :
    Proof Δ (good z (next x) (.app incT.programOf (Safe.args3 z x p))) := by
  let σ := Safe.args3 z x p
  have f : Proof Δ ((ready (.var 0) (.var 1) (.var 2)).subst σ) := by
    simp only [ready,fresh,good,data,val,SourceProgram.Checked.ok,checked,seq,symbolOk,envOk,fst,snd,equals,cons,
      SourceProgram.Checked.run,SourceProgram.Checked.args0,zeroCode,appCode,Evaluation.raw,
      SourceProgram.Checked.AllowanceRead.target,Formula.subst,Term.subst_binary,Term.subst_unary,
      Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
    exact h
  have r := incT.runAt _ f
  simp only [fst,snd,equals,cons,SourceProgram.Checked.run,SourceProgram.Checked.args0,zeroCode,
    appCode,next,Fuel.unary,Fuel.compose,SourceProgram.Checked.AllowanceRead.target,Evaluation.raw,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,numberSubst,Term.subst] at r
  exact .conjIntro (SeedSymbols.callOne (fixedSymbol .succ) h.conjRight.conjLeft) r

def twoAt (b : Bool) (h : Proof Δ (input z x y p q)) :
    Proof Δ (good z (join (gate b) x y) (.app (biT b).programOf (vec z x y p q))) := by
  let σ := vec z x y p q
  have f : Proof Δ ((input (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).subst σ) := by
    simp only [input,ready,fresh,good,data,val,SourceProgram.Checked.ok,checked,seq,symbolOk,envOk,fst,snd,equals,cons,
      SourceProgram.Checked.run,SourceProgram.Checked.args0,zeroCode,appCode,Evaluation.raw,
      SourceProgram.Checked.AllowanceRead.target,Formula.subst,Term.subst_binary,Term.subst_unary,
      Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
    exact h
  have r := (biT b).runAt _ f
  simp only [fst,snd,equals,cons,SourceProgram.Checked.run,SourceProgram.Checked.args0,zeroCode,
    appCode,join,Fuel.binary,Fuel.compose,SourceProgram.Checked.AllowanceRead.target,Evaluation.raw,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,numberSubst,Term.subst] at r
  exact .conjIntro (JournalCode.twoOk (fixedSymbol _) h.conjLeft.conjRight.conjLeft h.conjRight.conjLeft) r

end Verify
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer