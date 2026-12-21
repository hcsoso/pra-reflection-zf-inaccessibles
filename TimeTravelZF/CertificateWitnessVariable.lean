import TimeTravelZF.CertificateWitnessRaise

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

namespace Machine
open TreeScan.Travel (pair)
open Atomic (hd tl lhsAt rhsAt tag)
open Script.Scan (scopeValue)
open Bounds (inForm)
variable {r s k : Term n}

open ArityProgram (formulaArity)
open Script.Scan (needLive)

namespace Eigen
open Recover (fresh)
open Descent (room)

def fixLocal (l : Proof Δ (lower d i)) :
    Proof Δ (.eq (Action.term (.inst fresh) d (ref i)) (ref i)) := by
  refine casesOf (Internal.compare i d) ?_ ?_
  · have h : Proof (lower i d :: Δ) (lower i d) := assumeEq
    have e := mapTwo .nodeCode (.refl .zero) (bothSubZero (Recover.small (PRA.under _ l)) (Recover.small h))
    exact (Recover.instTerm d e).eqTrans ((Recover.substSame d).eqTrans e.symmEq)
  · exact Recover.substLow (PairRange.strictBound assumeEq)

def fixFree (d j : Term n) (h : Proof Δ (expression w y)) :
    Proof Δ (.eq (inside (.binary .add (.unary .succ d) j) d fresh (up y))
      (projected (.binary .add (.unary .succ d) j) (.unary .succ d) y)) :=
  (Recover.instTerm d (projectPlus _ _ _)).eqTrans
    ((componentInst j (raisedCancel d h)).eqTrans (projectPlus _ _ _).symmEq)

def fixRead (d i : Term n) (h : Proof Δ (expression w y)) :
    Proof Δ (.eq (inside i d fresh (up y)) (projected i (.unary .succ d) y)) := by
  refine casesOf (Internal.compare i (.unary .succ d)) ?_ ?_
  · have e : Proof (lower i (.unary .succ d) :: Δ) (lower i (.unary .succ d)) := assumeEq
    exact (Recover.instTerm d (projectMove _ _ e.symmEq)).eqTrans
      ((fixFree d _ (PRA.under _ h)).eqTrans (projectMove _ _ e))
  · have l : Proof (upper i (.unary .succ d) :: Δ)
        (lower (.unary .succ d) (.unary .succ i)) := PairRange.strictBound assumeEq
    have u := withinFromSub ((subBoth i d).symmEq.eqTrans (Recover.small l))
    exact (Recover.instTerm d (projectLow _ l)).eqTrans
      ((fixLocal u).eqTrans (projectLow _ l).symmEq)

end Eigen

end Machine

end Logic

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path