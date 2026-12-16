import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetFilter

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

namespace SetLog
open Support (clock)
open Support.Check (which)
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw

def choose (fallback : Program 1) :=
  ifOne Support.Check.Scope.gate (constNat 1 1) fallback

def pass (fallback : Program 1) (h : Proof Δ (applies x)) :
    Proof Δ (.eq (.unary (choose fallback) x) .one) :=
  Orient.selectYes h (oneEq _)

def fallback (h : Proof Δ (.eq (.unary gate x) .one)) :
    Proof Δ (.eq (.unary (choose gate) x) .one) :=
  Orient.split (applies x) (pass _ assumeEq)
    (Orient.selectNo (branchAssumption _) (PRA.under _ h))

def split (h : Proof Δ (.eq (.unary (choose gate) x) .one))
    (yes : Proof Δ (.imp (applies x) R))
    (no : Proof Δ (.imp (.eq (.unary gate x) .one) R)) : Proof Δ R := by
  refine Orient.split (applies x) (.impElim (PRA.under _ yes) assumeEq) ?_
  have e : Proof ((applies x).neg :: Δ) (.eq (.unary (choose gate) x) (.unary gate x)) :=
    Orient.selectNo (branchAssumption _) (.refl _)
  exact .impElim (PRA.under _ no) (e.symmEq.eqTrans (PRA.under _ h))

def shape (ok : Proof Δ (applies (Mixed.item k f j v pc l w u ctx xs ann refs))) :
    Proof Δ (Support.Check.Scope.shape w) := by
  rw [← Support.Check.Scope.substTest]
  exact (Test.correct _ Support.Check.Scope.basic).take
    ((Support.Check.Scope.equation _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans ok)

def noMinimum (k f j v pc l i w u ctx xs ann refs : Term n) :
    Proof Δ (applies (Mixed.item k f j v pc l (Minimum.savedFrame i w) u ctx xs ann refs)).neg := by
  let P := applies (Mixed.item k f j v pc l (Minimum.savedFrame i w) u ctx xs ann refs)
  have h := shape (branchAssumption (Δ := Δ) P)
  have e := Proof.conjRight (Env.unpack (Proof.refl (Δ := P :: Δ) (Minimum.savedFrame i w)))
  exact .impIntro (.impElim (nodeLive _ _) (e.symmEq.eqTrans
    (.conjLeft (.conjRight (.conjRight h)))))

open Minimum.Build (destinations)

def insertionSites (x y : Term n)
    (old : Proof Δ (destinations (withMinimum (choose gate)) log))
    (paid : Proof Δ (Internal.lower N (required (insertTarget i b c))))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (sc : Proof Δ (fitsAt (.unary .succ (size (Env.obj w))) c)) :
    Proof Δ (destinations (withMinimum (choose gate)) (insertLog N s x y log w c)) := by
  have grade := Support.Check.Origin.insertGrades paid
  have args := Support.Check.Scope.insertArgs live sc
  have L := Support.Check.Scope.build w (plus (clock s) .one) 3 (Support.Check.Scope.leftForm args)
  have R := Support.Check.Scope.build w (plus (clock s) .one) 4 (Support.Check.Scope.rightForm args)
  have left := Support.Check.Scope.admit N (post N s x .zero) y log (leftHole c) L
    (savedLive _ _ _ (nodeLive _ _))
  have right := Support.Check.Scope.admit N (post N (post N s x .zero) y .zero) y
    (firstLog N s x y log w c) (rightHole c) R (savedLive _ _ _ (nodeLive _ _))
  have one := register _ _ old (Proof.conjLeft grade)
    (.conjIntro (.conjLeft left) (pass _ (.conjRight left)))
  exact register _ _ one (.conjLeft (.conjRight grade))
    (.conjIntro (.conjLeft right) (pass _ (.conjRight right)))

def collectionSites (x : Term n)
    (old : Proof Δ (destinations (withMinimum (choose gate)) log))
    (paid : Proof Δ (Internal.lower N (required (collectTarget a c))))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ (size (Env.obj w)))) c)) :
    Proof Δ (destinations (withMinimum (choose gate)) (collectLog N s x log w a c)) := by
  have args := Support.Check.Scope.collectArgs live idx sc
  have shapeOK := Support.Check.Scope.build w (plus (clock s) (.numeral 5)) 5
    (Support.Check.Scope.collectForm args)
  have ok := Support.Check.Scope.admit N (output N s x (.numeral 4)) x log (colHole a c)
    shapeOK (savedLive _ _ _ (nodeLive _ _))
  exact register _ _ old (.conjLeft (Support.Check.Origin.collectionGrades paid))
    (.conjIntro (.conjLeft ok) (pass _ (.conjRight ok)))

end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
