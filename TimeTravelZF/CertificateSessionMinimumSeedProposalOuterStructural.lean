import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterLookupChildren
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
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

namespace Structural
open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.Prune (branch)
open FixedBook (full)
open Slot (registerNode registerContext)
open Inaccessible.Induction.Transfer.Index (legacy)
open Script.Scan (nonzeroTerm)
open TreeScan (ctx argument)
variable {x y z l r a b u g : Term n} {S : Slot 2}
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan
set_option maxHeartbeats 250000

def keeping (x g y : Term n) :=
  Formula.conj (.eq x (unaryCell 1 (argument x) g (TreeScan.lhs x)))
    (.conj (TreeScan.Travel.sub (argument x) g)
      (.conj (.eq (TreeScan.ctx (TreeScan.lhs x)) (argument x)) (.eq y .one)))
def keepProgram : Program 3 := Test.code (keeping (.var 0) (TreeScan.ctx (.var 0)) (.var 1))
theorem plain (x g y : Term n) : QuantifierFree (keeping x g y) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
theorem keepSub (σ : Fin n → Term m) :
    (keeping x g y).subst σ = keeping (x.subst σ) (g.subst σ) (y.subst σ) := by
  simp only [keeping,TreeScan.argument,TreeScan.ctx,TreeScan.fields,TreeScan.instr,
    TreeScan.lhs,Script.Scan.hd,Script.Scan.tl,TreeScan.Travel.sub,unaryCell,Stock.cellTerm,
    tagTerm,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,
    Term.subst_zero,numberSubst]
def readKeep (h : Proof Δ (.eq (.ternary keepProgram x y z) .one)) :
    Proof Δ (keeping x (TreeScan.ctx x) y) := by
  have k := (Test.correct (Safe.args3 x y z)
    (plain (.var 0) (TreeScan.ctx (.var 0)) (.var 1))).take h
  rw [keepSub] at k
  simp only [TreeScan.ctx,TreeScan.fields,Script.Scan.hd,Term.subst_unary,Term.subst] at k
  exact k
def writeKeep (h : Proof Δ (keeping x (TreeScan.ctx x) y)) :
    Proof Δ (.eq (.ternary keepProgram x y z) .one) := by
  refine (Test.correct (Safe.args3 x y z)
    (plain (.var 0) (TreeScan.ctx (.var 0)) (.var 1))).give ?_
  rw [keepSub]
  simp only [TreeScan.ctx,TreeScan.fields,Script.Scan.hd,Term.subst_unary,Term.subst]
  exact h

inductive Kind where
  | clash | keep | cut | unpack | split | witness | inst
namespace Kind
def rule : Kind → Program 3
  | .clash => clashRule
  | .keep => keepProgram
  | .cut => cutRule
  | .unpack => unpackRule
  | .split => splitRule
  | .witness => witnessRule
  | .inst => TreeScan.Inst.rule
def needL : Kind → Bool
  | .clash | .split => false
  | _ => true
def needR : Kind → Bool
  | .cut => true
  | _ => false
def flag (b : Bool) : Term n := if b then .one else .zero
def accepts (k : Kind) (x : Term n) :=
  Formula.eq (.ternary k.rule x (flag k.needL) (flag k.needR)) .one

def monotone (k : Kind) (x y z u v : Term n) :
    Proof [] (Lift.monotone k.rule x y z u v) := by
  cases k with
  | clash => exact .impIntro (.impIntro (PRA.under _ (PRA.under _ (FixedLookup.clash _ _ _ _ _))))
  | split => exact .impIntro (.impIntro (PRA.under _ (PRA.under _ (FixedLookup.split _ _ _ _ _))))
  | cut => exact Lift.cut _ _ _ _ _
  | unpack => exact Lift.unary 3 unpackP bothP _ _ _ _ _
  | witness => exact Lift.unary 6 _ _ _ _ _ _ _
  | inst => exact FixedLookup.inst _ _ _ _ _
  | keep =>
    let Γ := [Formula.eq (.ternary keepProgram x y z) .one,Lift.rises z v,Lift.rises y u]
    have a := readKeep (Δ := Γ) (x := x) (y := y) (z := z) (.logical (.premise .zero))
    have b : Proof Γ (Lift.rises y u) := .logical (.premise (.succ (.succ .zero)))
    exact .impIntro (.impIntro (.impIntro (writeKeep (.conjIntro a.conjLeft
      (.conjIntro a.conjRight.conjLeft (.conjIntro a.conjRight.conjRight.conjLeft
        (b.impElim a.conjRight.conjRight.conjRight)))))))
end Kind
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer