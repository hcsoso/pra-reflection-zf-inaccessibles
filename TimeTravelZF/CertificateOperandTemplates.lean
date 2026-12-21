import TimeTravelZF.CertificateOperandSubstitute

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Operand
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan (tagTerm joinCode)
open TreeScan.Library.Eval (atCode)
open TreeScan
open TreeScan.Library
open Path (component componentOk unary fromEnv)
open Path.ArithmeticRead (directValid)
open SourceProgram.Checked (quotedTerm quotedPair quotedOk normalized runOk)
open Script.Scan (needLive nonzeroTerm liveEq)
open ArityProgram (termArity)
open Bounds (inTerm)
open Translation (split)
open Walk (Action)
open Template (pairMove)
variable {f t u v z : Term n}

namespace Compute
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Path.ArithmeticRead.Traverse (call callEq five firstArg lastArg)
open Translation (fromTail fromLeft fromRight leftAt rightAt)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
variable {e s q : Term n}

def leafSchema : Formula 5 := leaf (.var 0) (.var 1)
def leafTemplate := leafRow (show Proof [leafSchema] leafSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def leafCheck (e a p b q : Term n) (h : Proof Δ (leaf e a)) :
    Proof Δ (done e (cons .zero a) (.app leafTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (leafSchema.subst ρ) := by
    simp only [leafSchema,leaf,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,numberSubst,
      Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := leafTemplate.runAt ρ u
  rw [subOutput] at v
  simp only [Path.ArithmeticRead.Traverse.base,Path.ArithmeticRead.Traverse.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,
    numberSubst,Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

def constantSchema : Formula 5 := constant (.var 0)
def constantTemplate := constantRow (show Proof [constantSchema] constantSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def constantCheck (e a p b q : Term n) (h : Proof Δ (constant e)) :
    Proof Δ (done e (cons .one .zero) (.app constantTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (constantSchema.subst ρ) := by
    simp only [constantSchema,constant,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,numberSubst,
      Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := constantTemplate.runAt ρ u
  rw [subOutput] at v
  simp only [Path.ArithmeticRead.Traverse.base,Path.ArithmeticRead.Traverse.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,
    numberSubst,Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

def singleSchema : Formula 5 := single (.var 0) (.var 1) (.var 2)
def singleTemplate := singleRow (show Proof [singleSchema] singleSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def singleCheck (e a p b q : Term n) (h : Proof Δ (single e a p)) :
    Proof Δ (done e (cons (.numeral 2) a) (.app singleTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (singleSchema.subst ρ) := by
    simp only [singleSchema,single,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,numberSubst,
      Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := singleTemplate.runAt ρ u
  rw [subOutput] at v
  simp only [Path.ArithmeticRead.Traverse.base,Path.ArithmeticRead.Traverse.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,
    numberSubst,Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

def addSchema : Formula 5 := double 3 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def addTemplate := addRow (show Proof [addSchema] addSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def addCheck (e a p b q : Term n) (h : Proof Δ (double 3 e a p b q)) :
    Proof Δ (done e (split (.numeral 3) a b) (.app addTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (addSchema.subst ρ) := by
    simp only [addSchema,double,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,numberSubst,
      Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := addTemplate.runAt ρ u
  rw [subOutput] at v
  simp only [Path.ArithmeticRead.Traverse.base,Path.ArithmeticRead.Traverse.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,
    numberSubst,Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

def mulSchema : Formula 5 := double 4 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def mulTemplate := mulRow (show Proof [mulSchema] mulSchema from .logical (.premise .zero))

set_option linter.unusedSimpArgs false in
def mulCheck (e a p b q : Term n) (h : Proof Δ (double 4 e a p b q)) :
    Proof Δ (done e (split (.numeral 4) a b) (.app mulTemplate.programOf (five e a p b q))) := by
  let ρ := five e a p b q
  have u : Proof Δ (mulSchema.subst ρ) := by
    simp only [mulSchema,double,Formula.subst,subGuard,subDone,split,cons,Term.subst_binary,numberSubst,
      Term.subst_zero,Term.subst_one,Term.subst]
    exact h
  have v := mulTemplate.runAt ρ u
  rw [subOutput] at v
  simp only [Path.ArithmeticRead.Traverse.base,Path.ArithmeticRead.Traverse.context,fst,snd,split,cons,Term.subst_binary,Term.subst_unary,
    numberSubst,Term.subst_zero,Term.subst_one,Term.subst] at v
  exact v

end Compute

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode