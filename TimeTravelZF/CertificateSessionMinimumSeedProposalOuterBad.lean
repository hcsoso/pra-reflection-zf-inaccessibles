import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterRoot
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

namespace TreeSyntax
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open SourceProgram (tagged paired literal)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Indexed (W fetch scan)
open Verify.Grammar (tagOk pairOk literalOk fixedLit fixedNum)
open Verify (gate)
variable {x y a b d : Term n} {p q s : Program 2}
def atomLeft (a b : Term n) :
    Proof Δ (ok (.binary (SourceProgram.paired (SourceProgram.termP.apply₂ Target.l W)
      (SourceProgram.termP.apply₂ Target.r W)) a b)) :=
  liftPair (number _ _ _ _) (number _ _ _ _)
def atomRule : Node SourceProgram.atomStep := by
  intro m Γ i x y d z child left right
  exact choose 0 (liftTag 6 (atomLeft _ _)) (liftTag 7 (atomLeft _ _))
def atomZero (d : Term n) : Proof Δ (At SourceProgram.atomStep SourceProgram.atomStep .zero d) :=
  null _ _ _ d (liftTag 6 (atomLeft _ _))
def atom (a b : Term n) : Proof Δ (ok (.binary (SourceProgram.atomP.apply₂ Target.raw W) a b)) :=
  Verify.Grammar.move (binaryComp SourceProgram.atomP _ _ (Scan.slots a b) (.refl _) (.refl _))
    (total atomZero atomRule _ _)
def formRule : Node SourceProgram.formStep := by
  intro m Γ i x y d z child left right
  exact choose 0 (atom _ _) (choose 1 (liftTag 8 child)
    (choose 2 (liftTag 9 (liftPair left right)) (liftTag 11 child)))
def formZero (d : Term n) : Proof Δ (At SourceProgram.formStep SourceProgram.formStep .zero d) :=
  null _ _ _ d (atom _ _)
def formRaw (x : Term n) : Proof Δ (ok (.unary SourceProgram.raw x)) :=
  Verify.Grammar.move (binaryComp SourceProgram.formP (.proj 0) (.zero 1) (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _))) (total formZero formRule _ _)

def formEq (x : Term n) : Proof Δ (.eq (.unary SourceProgram.generator x) (.unary SourceProgram.raw x)) := by
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e := (binaryComp Symbol.valid SourceProgram.raw _ σ (.refl _) (constantAt 2 _)).eqTrans
    (recognized (formRaw (Δ := Δ) x))
  exact Orient.selectYes e (.refl _)
def signed (x : Term n) : Proof Δ (ok (.unary SourceProgram.generator x)) :=
  Verify.Grammar.move (formEq _) (formRaw x)

def iterate (s : Program 2) :=
  Program.recNat (.proj 0 : Program 1) (s.apply₂ (.proj 0) (.proj 1))

def Preserves (s : Program 2) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (j l : Term m), Proof Γ (ok l) → Proof Γ (ok (.binary s j l))

def loopNext (h : Preserves s) (i a : Term n) (r : Proof Δ (ok (.binary (iterate s) i a))) :
    Proof Δ (ok (.binary (iterate s) (.unary .succ i) a)) := by
  let σ := Scan.inputs i (.binary (iterate s) i a) a
  have e := (recStep (Δ := Δ) i a (.proj 0) (s.apply₂ (.proj 0) (.proj 1))).eqTrans
    (binaryComp s _ _ σ (.equation (.proj 0 σ)) (.equation (.proj 1 σ)))
  exact Verify.Grammar.move e (h i _ r)

def loop (h : Preserves s) (i a : Term n) (init : Proof Δ (ok a)) :
    Proof Δ (ok (.binary (iterate s) i a)) := by
  let A := Formula.imp (ok (rise a)) (ok (.binary (iterate s) (.var 0) (rise a)))
  have q : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,ok,Verify.Grammar.valid,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (Verify.Grammar.move ((recBase a (.proj 0) _).eqTrans
        (.equation (.proj 0 _))) (.logical (.premise .zero)))
    · simp only [A,ok,Verify.Grammar.valid,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_one,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (loopNext h (.var 0) (rise a)
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  have v := Proof.allElim i q
  simp only [A,ok,Verify.Grammar.valid,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] at v
  exact v.impElim init

def closeRule (j : Nat) : Preserves (SourceProgram.tagged j (.proj 1)) := by
  intro m Γ i l h
  exact liftTag j (Verify.Grammar.move (.equation (.proj 1 (Scan.slots i l))) h)

def rep (a b : Term n) : Proof Δ (ok (.binary BookCode.rep a b)) := by
  have v : Proof Δ (ok (.binary BookCode.variableP a b)) := liftTag 0 (lit _ _ _)
  have z : Proof Δ (ok (.binary (Target.c (program (Source.Quote.lit 0))) a b)) :=
    Verify.Grammar.move (constantAt _ _) (fixedLit 0)
  have e : Proof Δ (ok (.binary BookCode.same a b)) :=
    Verify.Grammar.move (unaryComp EmbeddedCode.sameP _ (Scan.slots a b) (.refl _)) (same _)
  exact liftTag 10 (liftTag 9 (liftPair (liftTag 5 (liftPair v z)) e))

def linkRule : Preserves BookCode.link := by
  intro m Γ i l h
  exact liftTag 9 (liftPair (rep i l) (Verify.Grammar.move (.equation (.proj 1 (Scan.slots i l))) h))

def payload (a b : Term n) : Proof Δ (ok (.binary BookCode.payload a b)) := by
  have l : Proof Δ (ok (.binary (EmbeddedCode.least.apply₁ (.proj 0)) a b)) :=
    Verify.Grammar.move (unaryComp EmbeddedCode.least _ (Scan.slots a b) (.equation (.proj 0 _))) (least _)
  have z : Proof Δ (ok (.binary (SourceProgram.generator.apply₁ (.proj 1)) a b)) :=
    Verify.Grammar.move (unaryComp SourceProgram.generator _ (Scan.slots a b) (.equation (.proj 1 _)))
      (signed _)
  exact liftTag 9 (liftPair l (liftTag 9 (liftPair (matrix a b) (liftTag 8 z))))

def body (a b : Term n) : Proof Δ (ok (.binary BookCode.body a b)) :=
  Verify.Grammar.move (binaryComp BookCode.rows _ _ (Scan.slots a b) (.equation (.proj 0 _)) (.refl _))
    (loop linkRule a _ (payload a b))

def base (a b : Term n) : Proof Δ (ok (.binary BookCode.base a b)) :=
  Verify.Grammar.move (binaryComp (BookCode.enclose 10) _ _ (Scan.slots a b) (.refl _) (.refl _))
    (loop (closeRule 10) _ _ (body a b))

def badShape (a b : Term n) : Proof Δ (ok (.binary BookCode.bad a b)) :=
  Verify.Grammar.move (binaryComp (BookCode.enclose 11) _ _ (Scan.slots a b) (.equation (.proj 0 _)) (.refl _))
    (loop (closeRule 11) a _ (base a b))


def badOk : Proof Γ (ok bad) := by
  have v := badShape (Δ := Γ) (.var 0) (.var 1)
  exact Verify.Grammar.move (RootCode.yes _ _ (recognized v)) v

end TreeSyntax

namespace Positive
def live (u : Term 2) :
    Proof Γ (Script.Scan.nonzeroTerm (Evaluation.lower (address (TreeSyntax.guard u)))) :=
  TreeScan.Library.lowerLive _
end Positive
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer