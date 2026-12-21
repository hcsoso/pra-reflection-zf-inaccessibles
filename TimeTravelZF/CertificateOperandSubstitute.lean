import TimeTravelZF.CertificateOperandGuard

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

theorem subGoal {m : Nat} (σ : Fin n → Term m) :
    (goal a f y).subst σ = goal (a.subst σ) (f.subst σ) (y.subst σ) := by
  simp only [goal,equals,evaluated,projected,TupleSyntax.bin,quotedTerm,SourceProgram.Checked.run,
    SourceProgram.Checked.args0,zeroCode,appCode,cons,TupleSyntax.arithmetic,Action.term,
    Walk.left,Walk.value,Action.mode,Walk.parameter,Term.subst_binary,Term.subst_unary,
    Term.subst_ternary,numberSubst,Term.subst_one,Term.subst_zero]

theorem subJoint {m : Nat} (σ : Fin n → Term m) :
    (joint a f y).subst σ = joint (a.subst σ) (f.subst σ) (y.subst σ) := by
  simp only [joint,Assembly.conj,cons,Term.subst_binary,numberSubst,subGoal,subConclusion]

theorem subOutput {m : Nat} (σ : Fin n → Term m) :
    (output a e).subst σ = output (a.subst σ) (e.subst σ) := by
  simp only [output,subJoint,firstArg,lastArg,fst,snd,Term.subst_unary]

theorem subDone {m : Nat} (σ : Fin n → Term m) :
    (done e a p).subst σ = done (e.subst σ) (a.subst σ) (p.subst σ) := by
  simp only [done,checked,seq,cons,Path.ArithmeticRead.Traverse.base,Path.ArithmeticRead.Traverse.context,fst,snd,subOutput,Formula.subst,
    Term.subst_binary,Term.subst_unary]

theorem subReady {m : Nat} (σ : Fin n → Term m) :
    (ready e).subst σ = ready (e.subst σ) := by
  simp only [ready,available,checked,seq,cons,envOk,expression,Matching.linksAt,index,ticket,
    firstArg,lastArg,Path.ArithmeticRead.Traverse.depth,Path.ArithmeticRead.Traverse.base,Path.ArithmeticRead.Traverse.context,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_ternary,Term.subst_unary,Term.subst_one]

theorem subTermScope {m : Nat} (σ : Fin n → Term m) :
    (inTerm (index e) a).subst σ = inTerm (index (e.subst σ)) (a.subst σ) := by
  simp only [index,Path.ArithmeticRead.Traverse.depth,fst,snd,inTerm,Bounds.valid,Bounds.fitsWidth,nonzeroTerm,
    Formula.neg,scopeValue,Formula.subst,Term.subst_ternary,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,Term.subst_one]

theorem subGuard {m : Nat} (σ : Fin n → Term m) :
    (Guard e a).subst σ = Guard (e.subst σ) (a.subst σ) := by
  simp only [Guard,Formula.subst,subReady,subTermScope]

end Compute

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode