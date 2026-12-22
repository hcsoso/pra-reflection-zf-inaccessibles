import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditFoldBranch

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

variable (atoms : Atoms)
def engine : PathFold.Engine where
  measure := .leftCode
  branch := descend branch
  assemble := ascend (assemble atoms)
  accept := accept

def offered (r k p : Term n) :=
  Formula.imp ((engine atoms).smaller k r) (valid ((engine atoms).child k r) p)

structure Frame (Δ : List (Formula n)) (back : Bool) (r p q w g d x y a i : Term n) where
  fields : Fields Δ r w g d x y a i (tag back)
  ok : Proof Δ (inForm (Descent.room w d) a)
  left : Proof Δ (offered atoms r .zero p)
  right : Proof Δ (offered atoms r .one q)

variable {atoms}

def Frame.under (h : Frame atoms Δ back r p q w g d x y a i) (A : Formula n) :
    Frame atoms (A :: Δ) back r p q w g d x y a i :=
  ⟨h.fields.map (fun z => PRA.under _ z), PRA.under _ h.ok, PRA.under _ h.left, PRA.under _ h.right⟩

def Frame.move (h : Frame atoms Δ back r p q w g d x y a i) (eq : Proof Δ (.eq a b)) :
    Frame atoms Δ back r p q w g d x y b i :=
  { h with fields := h.fields.atSource eq, ok := Bounds.transport (mapOne ArityProgram.formulaArity eq) h.ok }

def Frame.useChild {j t : Term n} (h : Frame atoms Δ back r p q w g d x y a i)
    (dir : Bool) (childLaw : Proof Δ (offered atoms r k t))
    (eq : Proof Δ (.eq ((engine atoms).child k r) (pack w u v x y b j (tag dir))))
    (lt : Proof Δ (lower a (.unary .succ b))) (ok : Proof Δ (inForm (Descent.room w v) b)) :
    Proof Δ (Scope.correct dir w u v b t) := by
  have child := unpack eq
  have s := TreeScan.replaceBound h.fields.source.symmEq (mapOne .succ child.source.symmEq) lt
  exact recover dir child (childLaw.impElim s) ok

variable (atoms)

def goal (back : Bool) (r p q w g d _x _y a : Term n) :=
  Scope.correct back w g d a ((engine atoms).combine r p q)

def Case (back : Bool) (r p q w g d x y a i : Term n) :=
  ∀ {Γ : List (Formula n)}, Frame atoms Γ back r p q w g d x y a i → Proof Γ (goal atoms back r p q w g d x y a)

variable {atoms}

def atAtom (h : Frame atoms Δ back r p q w g d x y (cons .zero a) i) :
    Proof Δ (goal atoms back r p q w g d x y (cons .zero a)) := by
  have e := (upEq atoms back h.fields (.refl _) (.refl _) p q).eqTrans (firstCase _ _ _ _)
  exact invCode e (atoms.atAtom back w g d h.ok)

def atNeg (h : Frame atoms Δ back r p q w g d x y (cons .one a) i) :
    Proof Δ (goal atoms back r p q w g d x y (cons .one a)) := by
  have e := (down back h.fields (.refl _) (.refl _) .zero).eqTrans (secondCase _ _ _ _)
  have l := h.useChild (!back) h.left e (rightBound _ _) (Bounds.transport (Bounds.negativeArity a) h.ok)
  have z := (upEq atoms back h.fields (.refl _) (.refl _) p q).eqTrans (secondCase _ _ _ _)
  exact invCode z (negativeStep back g l)

def childScope (ok : Proof Δ (inForm (Descent.room w d) (cons (.numeral 3) a))) :
    Proof Δ (inForm (Descent.room w (.unary .succ d)) a) := by
  have v := Bounds.childBound ok
  exact TreeScan.scopedBy (Script.Scan.needLive v) (TreeScan.replaceBound
    (mapOne .succ (addSucc w d).symmEq) (.refl _) (TreeScan.slotBound v))

def atEx (h : Frame atoms Δ back r p q w g d x y (cons (.numeral 3) a) i) :
    Proof Δ (goal atoms back r p q w g d x y (cons (.numeral 3) a)) := by
  have e := (down back h.fields (.refl _) (.refl _) .zero).eqTrans (fourthCase _ _ _ _)
  have l := h.useChild back h.left e (rightBound _ _) (childScope h.ok)
  have z := (upEq atoms back h.fields (.refl _) (.refl _) p q).eqTrans (fourthCase _ _ _ _)
  exact invCode z (exStep back g d l)


end RootFold
end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
