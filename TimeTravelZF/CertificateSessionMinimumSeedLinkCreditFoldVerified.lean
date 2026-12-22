import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditFoldDispatch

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
def sides (h : Fields Δ r w g d x y a i s)
    (ok : Proof Δ (inForm (Descent.room w d) a))
    (left : Proof Δ (offered atoms r .zero p)) (right : Proof Δ (offered atoms r .one q)) (back : Bool) :
    Proof Δ (.imp (.eq s (tag back)) (goal atoms back r p q w g d x y a)) := by
  let E := Formula.eq s (tag back)
  have e : Proof (E :: Δ) E := assumeEq
  exact .impIntro (evaluate (i := i) ⟨(h.map (fun z => PRA.under E z)).atSign e,
    PRA.under _ ok,PRA.under _ left,PRA.under _ right⟩)

variable (atoms)
def localStep : (engine atoms).Local := by
  intro j Γ r p q left right
  refine encode (.impIntro (.conjIntro ?_ ?_))
  · exact sides (atoms := atoms) (Fields.refl r) (.logical (.premise .zero))
      (PRA.under _ left) (PRA.under _ right) false
  · exact sides (atoms := atoms) (Fields.refl r) (.logical (.premise .zero))
      (PRA.under _ left) (PRA.under _ right) true

def run (back : Bool) (w g d a : Term n) :=
  (engine atoms).run (Machine.pack w g d .zero .zero a .zero (tag back))

def certify (back : Bool) (w g d : Term n)
    (ok : Proof Δ (inForm (Descent.room w d) a)) :
    Proof Δ (Scope.correct back w g d a (run atoms back w g d a)) :=
  recover back (unpack (.refl _)) ((engine atoms).correct (localStep atoms) _) ok

end RootFold
end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
