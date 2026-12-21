import TimeTravelZF.CertificatePageRequests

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
set_option maxHeartbeats 1800000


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
open TreeScan.Travel (fst snd pair)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth)
open ClaimCode.Path.ArithmeticRead.Logic (Atomic.parts Atomic.tagLimit)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
open Target (choose)
variable {e s q : Term n}


open ObjectWalk
open ClaimCode.Path.ArithmeticRead (direct)

open TreeScan.Travel.Inputs.Archive TreeScan.Travel.Inputs.Archive.Links
open TreeScan.Travel (mapped)
open CleanRead.Build (width context board leftEnv rightEnv ready args)
variable {f g : Term n}

/-- Only the right operand is known to be a quoted arithmetic formula.
The left operand ranges over all compatible codes. -/
def atPair (q v s x y : Term n) :=
  Formula.imp (compatible q v) (Joint.valid q v s x y)

def checkAt (v s x y : Term n) :=
  Formula.all (atPair (.var 0) (rise v) (rise s) (rise x) (rise y))

theorem subPair {m : Nat} (σ : Fin n → Term m) :
    (atPair q v s x y).subst σ =
      atPair (q.subst σ) (v.subst σ) (s.subst σ) (x.subst σ) (y.subst σ) := by
  simp only [atPair,compatible,Links.shape,rank,Joint.valid,Joint.inScope,Joint.mask,
    ObjectWalk.compare,ObjectWalk.check,ObjectWalk.addr,ObjectWalk.world,pair,mapped,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one]
  have h : (Joint.probe (n := n)).subst σ = Joint.probe := by
    simp only [Joint.probe,Joint.edges,Joint.dots2,TreeScan.push,pair,Term.subst_binary,
      Term.subst_one,Term.subst_zero]
  rw [h]

def applyAt (h : Proof Δ (checkAt v s x y)) (ok : Proof Δ (compatible q v)) :
    Proof Δ (Joint.valid q v s x y) := by
  have r := Proof.allElim q h
  unfold Formula.instantiate at r
  rw [subPair,dropRise,dropRise,dropRise,dropRise] at r
  exact r.impElim ok

theorem subCheck {m : Nat} (σ : Fin n → Term m) :
    (checkAt v s x y).subst σ =
      checkAt (v.subst σ) (s.subst σ) (x.subst σ) (y.subst σ) := by
  have e (t : Term n) : (rise t).subst (Fin.cases (.var (n := m+1) 0)
      (fun i => (σ i).rename Fin.succ)) = rise (t.subst σ) := by
    unfold rise
    rw [Term.subst_rename]
    induction t with
    | var i => rfl
    | app p xs ih =>
      simp only [Term.subst,Term.rename]
      exact congrArg (Term.app p) (funext ih)
  rw [checkAt,Formula.subst,subPair,e,e,e,e]
  rfl

theorem shiftCheck :
    (checkAt v s x y).weaken = checkAt (rise v) (rise s) (rise x) (rise y) := by
  unfold Formula.weaken
  rw [← Formula.subst_var ((checkAt v s x y).rename Fin.succ),Formula.subst_rename,subCheck]
  have e (t : Term n) : t.subst (Term.var ∘ Fin.succ) = rise t := by
    unfold rise
    rw [← Term.subst_var (t.rename Fin.succ),Term.subst_rename]
  rw [e,e,e,e]

end Build
end MixedRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked