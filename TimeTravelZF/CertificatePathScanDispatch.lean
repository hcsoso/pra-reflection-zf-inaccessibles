import TimeTravelZF.CertificatePathScanLaw

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Traverse
open Translation (split fromTail fromLeft fromRight leftAt rightAt)
variable {e : Term n} {back : Bool}

open Script.Scan (scopeValue needLive)
open ArityProgram (termArity)
open Bounds (inTerm)
open Descent (bump bumpZero bumpNext normalize give take)
variable {s : Term n}

def Case (back : Bool) (s a : Term n) := ∀ {Γ : List (Formula n)},
  Proof Γ (prior back a s) → Proof Γ (ready (fst s)) → Proof Γ (inTerm (snd s) a) →
    Proof Γ (result back a (fst s))

def changeCase (e : Proof Δ (.eq a b)) (h : Proof Δ (prior back a s))
    (v : Proof Δ (ready (fst s))) (ok : Proof Δ (inTerm (snd s) a)) (r : Case back s b) :
    Proof Δ (result back a (fst s)) :=
  move e (r (liveEq (mapTwo (Prefix.before (test back)) e (.refl s)) h)
    v (Bounds.transport (mapOne termArity e) ok))

def dispatch (j : Nat) (tag x : Term n)
    (yes : Case back s (cons (.numeral j) x))
    (no : Case back s (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred tag)) x)) :
    Case back s (cons (Nat.repeat (Term.unary .succ) j tag) x) := by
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
    Case back s x := fun _ _ ok => .absurd (.impElim (needLive ok) bad)

def unpack (j : Nat) (x : Term n) (r : ∀ a b : Term n, Case back s (Translation.split (.numeral j) a b)) :
    Case back s (cons (.numeral j) x) := by
  intro Γ h vld ok
  exact changeCase (mapTwo .nodeCode (.refl _) (PairRange.allPairs x).symmEq) h vld ok (r _ _)


def variableRule (back : Bool) (s i : Term n) : Case back s (cons .zero i) := by
  intro Γ _ h _
  exact changeCode (varEq back i _) (variableChecked back i h.conjRight.conjRight h.conjLeft h.conjRight.conjLeft)

def literalRule (back : Bool) (s a : Term n) : Case back s (cons .one a) := by
  intro Γ _ h ok
  refine move (mapTwo .nodeCode (.refl _) (Bounds.literalBound ok)) ?_
  exact changeCode (zeroEq back _) (zeroChecked back _ _ h.conjRight.conjRight)

def successorRule (back : Bool) (s a : Term n) : Case back s (cons (.numeral 2) a) := by
  intro Γ old h ok
  have child := use old h (rightBound _ _) (Bounds.transport (Bounds.nextEq a) ok)
  exact changeCode (succEq back _ _) (changeEnds (succRead _ _ _ _ _) (succRead _ _ _ _ _)
    (Successor.run h.conjRight.conjRight child))

end Traverse

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path