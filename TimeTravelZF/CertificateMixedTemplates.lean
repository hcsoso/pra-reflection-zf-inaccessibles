import TimeTravelZF.CertificateMixedRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 2000000


namespace MixedRead
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

open TreeScan (tagTerm joinCode replaceBound extendBound incBound capMax maxBounds)
open TreeScan.Travel.Denials (rank negRank pairRank binderRank)
open TreeScan.Travel.Inputs.Archive.Links (Signature.atom)
open NumeralOrder (bound boundOk liftBound leftMove)
open AllowanceRead (target)
open AnswerCode.Route.Enumeration (costOf costAtom costNeg costBind costPair)
open ClaimCode.Operand (fourOk sixOk)

namespace Build
open CleanRead.Build (width board leftEnv rightEnv ready args)
open TreeScan.Travel (fst snd pair)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth)
open ClaimCode.Path.ArithmeticRead.Logic (Atomic.parts Atomic.tagLimit)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
open Target (choose)
variable {e s q : Term n}

def sameSchema : Formula 5 := sameInput (.var 0) (.var 1) (.var 3)
def sameTemplate := sameRow (show Proof [sameSchema] sameSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def sameCheck (e a p b q : Term n) (h : Proof Δ (sameInput e a b)) :
    Proof Δ (done e (cons .zero (split (.numeral 0) a b)) (.app sameTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (sameSchema.subst ρ) := by
    simp only [sameSchema,sameInput,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,
      numberSubst,Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := sameTemplate.runAt ρ u
  rw [subGoal] at v
  simp only [width,CleanRead.Build.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,numberSubst,
    Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

def lessSchema : Formula 5 := lessInput (.var 0) (.var 1) (.var 3)
def lessTemplate := lessRow (show Proof [lessSchema] lessSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def lessCheck (e a p b q : Term n) (h : Proof Δ (lessInput e a b)) :
    Proof Δ (done e (cons .zero (split (.numeral 1) a b)) (.app lessTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (lessSchema.subst ρ) := by
    simp only [lessSchema,lessInput,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,
      numberSubst,Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := lessTemplate.runAt ρ u
  rw [subGoal] at v
  simp only [width,CleanRead.Build.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,numberSubst,
    Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

def negativeSchema : Formula 5 := negativeInput (.var 0) (.var 1) (.var 2)
def negativeTemplate := negativeRow (show Proof [negativeSchema] negativeSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def negativeCheck (e a p b q : Term n) (h : Proof Δ (negativeInput e a p)) :
    Proof Δ (done e (cons .one a) (.app negativeTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (negativeSchema.subst ρ) := by
    simp only [negativeSchema,negativeInput,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,
      numberSubst,Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := negativeTemplate.runAt ρ u
  rw [subGoal] at v
  simp only [width,CleanRead.Build.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,numberSubst,
    Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

def existsAtSchema : Formula 5 := existsAtInput (.var 0) (.var 1) (.var 2)
def existsAtTemplate := existsAtRow (show Proof [existsAtSchema] existsAtSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def existsAtCheck (e a p b q : Term n) (h : Proof Δ (existsAtInput e a p)) :
    Proof Δ (done e (cons (.numeral 3) a) (.app existsAtTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (existsAtSchema.subst ρ) := by
    simp only [existsAtSchema,existsAtInput,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,
      numberSubst,Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := existsAtTemplate.runAt ρ u
  rw [subGoal] at v
  simp only [width,CleanRead.Build.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,numberSubst,
    Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

def bothSchema : Formula 5 := bothInput (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def bothTemplate := bothRow (show Proof [bothSchema] bothSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def bothCheck (e a p b q : Term n) (h : Proof Δ (bothInput e a p b q)) :
    Proof Δ (done e (split (.numeral 2) a b) (.app bothTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (bothSchema.subst ρ) := by
    simp only [bothSchema,bothInput,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,
      numberSubst,Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := bothTemplate.runAt ρ u
  rw [subGoal] at v
  simp only [width,CleanRead.Build.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,numberSubst,
    Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

end Build

end MixedRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
