import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditFoldFrame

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

namespace Logic
open Translation (split)
variable {e : Term n} {back : Bool}

open Maximal (existsCode)
open Assembly (row)

namespace RootFold
open Machine hiding Frame Case change dispatch evaluate node down upEq atAnd atAtom atNeg atEx
open Uniform.Fields.Root (baseWidth)
open Uniform.Fields.Root.Scope (Atoms subFormula subEmit)
open Uniform.Fields.Root
set_option maxHeartbeats 1800000
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

variable {atoms : Atoms}
def atAnd (h : Frame atoms Δ back r p q w g d x y (split (.numeral 2) a b) i) :
    Proof Δ (goal atoms back r p q w g d x y (split (.numeral 2) a b)) := by
  have l := pairFields.left (Γ := Δ) a b
  have t := pairFields.right (Γ := Δ) a b
  have e := (down back h.fields l t .zero).eqTrans (thirdCase _ _ _ _)
  have f := (down back h.fields l t .one).eqTrans (thirdCase _ _ _ _)
  have u := e.eqTrans (mapTwo .pairCode (zeroBranch _ _) (.refl _))
  have v := f.eqTrans (mapTwo .pairCode (succBranch _ _ _) (.refl _))
  have ok := Bounds.splitAt (Bounds.andArity a b) h.ok
  have left := h.useChild back h.left u (Translation.lhsLt _ _ _) ok.conjLeft
  have right := h.useChild back h.right v (Translation.rhsLt _ _ _) ok.conjRight
  have z := (upEq atoms back h.fields l t p q).eqTrans (thirdCase _ _ _ _)
  exact invCode z (andStep back g left right)

def formulaMove (back : Bool) (w d : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Scope.formula back w d a) (Scope.formula back w d b)) := by
  cases back with
  | false => exact formMove _ _ (mapTwo Projected.formP h (.refl _))
  | true => exact mapTwo Shift.form (mapTwo Target.formP h (.refl _)) (.refl _)

def change (h : Frame atoms Δ back r p q w g d x y a i) (eq : Proof Δ (.eq a b))
    (k : Case atoms back r p q w g d x y b i) :
    Proof Δ (goal atoms back r p q w g d x y a) :=
  invCast (formulaMove _ _ _ eq) (formulaMove _ _ _ eq) (k (h.move eq))



open Descent (bump bumpZero bumpNext)
open Script.Scan (needLive)
open ArityProgram (formulaArity)

def dispatch (j : Nat) (k a : Term n)
    (yes : Case atoms back r p q w g d x y (cons (.numeral j) a) i)
    (no : Case atoms back r p q w g d x y (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred k)) a) i) :
    Case atoms back r p q w g d x y (cons (Nat.repeat (Term.unary .succ) j k) a) i := by
  intro Γ h
  refine casesOf (zeroCases k) ?_ ?_
  · have e : Proof (.eq k .zero :: Γ) (.eq k .zero) := assumeEq
    have v := bump j e
    rw [bumpZero] at v
    exact change (h.under _) (mapTwo .nodeCode v (.refl a)) yes
  · let E := Formula.eq k (.unary .succ (.unary .pred k))
    have e : Proof (E :: Γ) E := assumeEq
    have v := bump j e
    rw [bumpNext] at v
    exact change (h.under E) (mapTwo .nodeCode v (.refl a)) no

def node (k a : Term n) : Case atoms back r p q w g d x y (cons k a) i := by
  refine dispatch 0 k a (fun h => atAtom h) ?_
  refine dispatch 1 _ a (fun h => atNeg h) ?_
  refine dispatch 2 _ a ?_ ?_
  · intro Γ h
    exact change h (mapTwo .nodeCode (.refl _) (PairRange.allPairs a).symmEq) (fun j => atAnd j)
  refine dispatch 3 _ a (fun h => atEx h) ?_
  intro Γ h
  exact .absurd (.impElim (needLive h.ok) (Bounds.overflow Bounds.formRows _ a))

def evaluate (h : Frame atoms Δ back r p q w g d x y a i) :
    Proof Δ (goal atoms back r p q w g d x y a) := by
  have nz : Proof Δ (nonzeroTerm a) :=
    .impIntro (.impElim (PRA.under _ (needLive h.ok))
      ((mapOne formulaArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.formRows)))
  exact change h (PairRange.nonempty nz).symmEq (node _ _)


end RootFold
end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
