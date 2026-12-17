import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularPadding

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Seal.Regular
open TriggerDraw

def status (N g s x k : Term n) :=
  let t := stage N s x k
  Formula.conj (.eq (execute N s x k) (.unary .succ t))
    (.conj (tracked N (history g x k) t x)
      (.conj (.eq (amount t) (.binary .sub (amount s) k))
        (.conj (.eq (pin t) (pin s)) (.eq (count t) (plus (count s) (plus k k))))))

def claim (N g s x k : Term n) :=
  Formula.imp (tracked N g s x) (.imp (Internal.lower (amount s) (.unary .succ k)) (status N g s x k))

def report (run : Proof Δ (.eq (execute N s x k) (.unary .succ t)))
    (path : Proof Δ (tracked N (history g x k) t x))
    (budget : Proof Δ (.eq (amount t) (.binary .sub (amount s) k)))
    (pointer : Proof Δ (.eq (pin t) (pin s)))
    (width : Proof Δ (.eq (count t) (plus (count s) (plus k k)))) :
    Proof Δ (status N g s x k) := by
  have et := (mapOne .pred run).eqTrans (predSucc _)
  have ctrl := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode et))
  exact .conjIntro (run.eqTrans (mapOne .succ et.symmEq))
    (.conjIntro (cast (.refl _) et.symmEq path)
      (.conjIntro ((mapOne .leftCode ctrl).eqTrans budget)
        (.conjIntro ((mapOne .rightCode ctrl).eqTrans pointer)
          ((mapOne Lists.size (mapOne .leftCode (mapOne .rightCode et))).eqTrans width))))

def start (N g s x : Term n) : Proof Δ (claim N g s x .zero) := by
  refine .impIntro (.impIntro (report (nilRun N s x) ?_ (subZero _).symmEq (.refl _) ?_))
  · exact cast (nilHistory _ _).symmEq (.refl _) (PRA.under _ (branchAssumption _))
  · exact ((mapTwo .add (.refl _) (addZero .zero)).eqTrans (addZero _)).symmEq

def enough (bound : Proof Δ (Internal.lower a (.unary .succ (.unary .succ k))))
    (budget : Proof Δ (.eq b (.binary .sub a k))) :
    Proof Δ (Internal.lower b (.unary .succ .one)) := by
  have pos := liveEq (subSucc _ _) (diffLive bound)
  have prior := Proof.impElim (zeroCases _) (diffLive (withinPrev bound))
  exact replaceBound (prior.symmEq.eqTrans budget.symmEq) (.refl _) (incBound (atLeastOne pos))

def growWidth (N x : Term n) (width : Proof Δ (.eq (count t) (plus (count s) (plus k k)))) :
    Proof Δ (.eq (count (output N t x .one)) (plus (count s) (plus (.unary .succ k) (.unary .succ k)))) := by
  have unit (a : Term n) : Proof Δ (.eq (plus a .one) (.unary .succ a)) :=
    (addSucc a .zero).eqTrans (mapOne .succ (addZero _))
  have l := (outputCount (Δ := Δ) N t x .one).eqTrans
    ((unit _).eqTrans (mapOne .succ ((unit _).eqTrans (mapOne .succ width))))
  have r := (mapTwo .add (Proof.refl (Δ := Δ) (count s))
    ((addSucc (.unary .succ k) k).eqTrans (mapOne .succ (succAdd _ _)))).eqTrans
    ((addSucc _ _).eqTrans (mapOne .succ (addSucc _ _)))
  exact l.eqTrans r.symmEq

def advance (ih : Proof Δ (claim N g s x k)) : Proof Δ (claim N g s x (.unary .succ k)) := by
  let P := tracked N g s x
  let B := Internal.lower (amount s) (.unary .succ (.unary .succ k))
  have prior := Proof.impElim (Proof.impElim (PRA.under B (PRA.under P ih))
    (PRA.under B (branchAssumption P))) (withinPrev (branchAssumption B))
  have path := Proof.conjLeft (Proof.conjRight prior)
  have rest := Proof.conjRight (Proof.conjRight prior)
  have budget := Proof.conjLeft rest
  have room := enough (branchAssumption B) budget
  have can := ready path room
  have ctrl := Birth.decrement N x .one (Birth.notLast room)
  exact .impIntro (.impIntro (report (nextRun (.conjLeft prior) can)
    (cast (nextHistory _ _ _).symmEq (.refl _) (stay .one path can (.succNotZero .zero)))
    ((mapOne .leftCode ctrl).eqTrans ((pairFields.left _ _).eqTrans
      ((mapOne .pred budget).eqTrans (subSucc _ _).symmEq)))
    ((mapOne .rightCode ctrl).eqTrans ((pairFields.right _ _).eqTrans (.conjLeft (.conjRight rest))))
    (growWidth _ _ (.conjRight (.conjRight rest)))))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
