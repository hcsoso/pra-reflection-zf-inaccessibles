
import TimeTravelZF.CertificateMixedPrefix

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


def Case (s a : Term n) := ∀ {Γ : List (Formula n)},
  Proof Γ (prior a s) → Proof Γ (ready s) → Proof Γ (inForm (arity a) a) →
    Proof Γ (result a s)

def changeCase (e : Proof Δ (.eq a b)) (h : Proof Δ (prior a s))
    (v : Proof Δ (ready s)) (ok : Proof Δ (inForm (arity a) a)) (r : Case s b) :
    Proof Δ (result a s) :=
  move e (r (liveEq (mapTwo (Prefix.before test) e (.refl s)) h)
    v (exactWidth (Bounds.transport (mapOne formulaArity e) ok)))

def dispatch (j : Nat) (tag x : Term n)
    (yes : Case s (cons (.numeral j) x))
    (no : Case s (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred tag)) x)) :
    Case s (cons (Nat.repeat (Term.unary .succ) j tag) x) := by
  intro Γ h vld ok
  refine casesOf (zeroCases tag) ?_ ?_
  · have e : Proof (.eq tag .zero :: Γ) (.eq tag .zero) := .logical (.premise .zero)
    have v := bump j e
    rw [bumpZero] at v
    exact changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) (PRA.under _ vld) (PRA.under _ ok) yes
  · let E := Formula.eq tag (.unary .succ (.unary .pred tag))
    have e : Proof (E :: Γ) E := .logical (.premise .zero)
    have v := bump j e
    rw [bumpNext] at v
    exact changeCase (mapTwo .nodeCode v (.refl x)) (PRA.under _ h) (PRA.under _ vld) (PRA.under _ ok) no

def impossible (bad : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary formulaArity x) .zero)) :
    Case s x := fun _ _ ok => .absurd (.impElim (needLive ok) bad)

def unpack (j : Nat) (x : Term n) (r : ∀ a b : Term n, Case s (Translation.split (.numeral j) a b)) :
    Case s (cons (.numeral j) x) := by
  intro Γ h vld ok
  exact changeCase (mapTwo .nodeCode (.refl _) (PairRange.allPairs x).symmEq) h vld ok (r _ _)




open ClaimCode.Path.ArithmeticRead.Logic.Atomic (hd tl parts tagLimit)
def atomRule (s a : Term n) : Case s (cons .zero a) := by
  intro Γ _ ctx ok
  have valid := Bounds.transport (Bounds.atomicArity a) ok
  refine TreeScan.Orient.split (.eq (hd a) .zero) ?_ ?_
  · have eq : Proof (.eq (hd a) .zero :: Γ) (.eq (hd a) .zero) := .logical (.premise .zero)
    have e := mapTwo .nodeCode (.refl .zero) ((PRA.under _ (parts valid)).eqTrans
      (mapTwo .nodeCode eq (PairRange.allPairs (tl a)).symmEq))
    have u := exactWidth (Bounds.transport (mapOne formulaArity e) (PRA.under _ ok))
    exact move e (codeEq (sameEq _ _ _) (sameCheck _ _ _ _ _ (.conjIntro (PRA.under _ ctx) u)))
  · have eq := (PRA.under (Formula.eq (hd a) .zero).neg (tagLimit valid)).impElim
      (.logical (.premise .zero))
    have e := mapTwo .nodeCode (.refl .zero) ((PRA.under _ (parts valid)).eqTrans
      (mapTwo .nodeCode eq (PairRange.allPairs (tl a)).symmEq))
    have u := exactWidth (Bounds.transport (mapOne formulaArity e) (PRA.under _ ok))
    exact move e (codeEq (lessEq _ _ _) (lessCheck _ _ _ _ _ (.conjIntro (PRA.under _ ctx) u)))

def negRule (s a : Term n) : Case s (cons .one a) := by
  intro Γ old h ok
  have child := use old h (rightBound _ _) (Bounds.transport (Bounds.negativeArity a) ok)
  exact codeEq (negativeEq _ _) (negativeCheck _ _ _ _ _ (.conjIntro (.conjIntro h ok) child))

def binderRule (s a : Term n) : Case s (cons (.numeral 3) a) := by
  intro Γ old h ok
  have child := use old h (rightBound _ _) (Bounds.childBound ok)
  exact codeEq (existsAtEq _ _) (existsAtCheck _ _ _ _ _ (.conjIntro (.conjIntro h ok) child))

def bothRule (s a b : Term n) : Case s (split (.numeral 2) a b) := by
  intro Γ old h ok
  have both := Bounds.splitAt (Bounds.andArity a b) ok
  have l := use old h (Translation.lhsLt _ _ _) both.conjLeft
  have r := use old h (Translation.rhsLt _ _ _) both.conjRight
  exact codeEq (bothEq _ _ _) (bothCheck _ _ _ _ _ (.conjIntro (.conjIntro h ok) (.conjIntro l r)))

end Build

end MixedRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
