import TimeTravelZF.CertificateOperandPrefix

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

def Case (s a : Term n) := ∀ {Γ : List (Formula n)},
  Proof Γ (prior a s) → Proof Γ (ready s) → Proof Γ (inTerm (index s) a) →
    Proof Γ (result a s)

def changeCase (e : Proof Δ (.eq a b)) (h : Proof Δ (prior a s))
    (v : Proof Δ (ready s)) (ok : Proof Δ (inTerm (index s) a)) (r : Case s b) :
    Proof Δ (result a s) :=
  move e (r (liveEq (mapTwo (Prefix.before test) e (.refl s)) h)
    v (Bounds.transport (mapOne termArity e) ok))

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

def impossible (bad : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary termArity x) .zero)) :
    Case s x := fun _ _ ok => .absurd (.impElim (needLive ok) bad)

def unpack (j : Nat) (x : Term n) (r : ∀ a b : Term n, Case s (Translation.split (.numeral j) a b)) :
    Case s (cons (.numeral j) x) := by
  intro Γ h vld ok
  exact changeCase (mapTwo .nodeCode (.refl _) (PairRange.allPairs x).symmEq) h vld ok (r _ _)



def variableRule (s i : Term n) : Case s (cons .zero i) := by
  intro Γ _ h ok
  exact codeEq (varEq i _) (leafCheck _ _ _ _ _ (.conjIntro h ok))

def literalRule (s a : Term n) : Case s (cons .one a) := by
  intro Γ _ h ok
  have eq := mapTwo .nodeCode (.refl .one) (Bounds.literalBound ok)
  have u := Bounds.transport (mapOne termArity eq) ok
  exact move eq (codeEq (zeroEq _) (constantCheck _ _ _ _ _ (.conjIntro h u)))

def successorRule (s a : Term n) : Case s (cons (.numeral 2) a) := by
  intro Γ old h ok
  have child := use old h (rightBound _ _) (Bounds.transport (Bounds.nextEq a) ok)
  exact codeEq (succEq _ _) (singleCheck _ _ _ _ _ (.conjIntro (.conjIntro h ok) child))

def addRule (s a b : Term n) : Case s (split (.numeral 3) a b) := by
  intro Γ old h ok
  have both := Bounds.splitAt (Bounds.plusEq a b) ok
  have l := use old h (Translation.lhsLt _ _ _) both.conjLeft
  have r := use old h (Translation.rhsLt _ _ _) both.conjRight
  exact codeEq (addEq _ _ _) (addCheck _ _ _ _ _ (.conjIntro (.conjIntro h ok) (.conjIntro l r)))

def mulRule (s a b : Term n) : Case s (split (.numeral 4) a b) := by
  intro Γ old h ok
  have both := Bounds.splitAt (Bounds.timesEq a b) ok
  have l := use old h (Translation.lhsLt _ _ _) both.conjLeft
  have r := use old h (Translation.rhsLt _ _ _) both.conjRight
  exact codeEq (mulEq _ _ _) (mulCheck _ _ _ _ _ (.conjIntro (.conjIntro h ok) (.conjIntro l r)))

end Compute

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode