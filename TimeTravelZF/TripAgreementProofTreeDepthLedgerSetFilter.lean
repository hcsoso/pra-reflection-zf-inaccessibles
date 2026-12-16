import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetAdmission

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

def applies (x : Term n) := Formula.eq (.unary Support.Check.Scope.gate x) .one

def filter (op : Program 2) : Program 2 :=
  ifOne (Support.Check.Scope.gate.apply₁ (.proj 0)) op (constNat 2 1)

variable {op : Program 2}

def selectEq (x s : Term n) :
    Proof Δ (.eq (.binary (Support.Check.Scope.gate.apply₁ (.proj 0)) x s)
      (.unary Support.Check.Scope.gate x)) :=
  unaryComp _ _ (Path.binaryArgs x s) (.equation (.proj 0 _))

def read (h : Proof Δ (Entries.valid (filter op) s x)) (hit : Proof Δ (applies x)) :
    Proof Δ (Entries.valid op s x) := by
  have e : Proof Δ (.eq (.binary (filter op) x s) (.binary op x s)) :=
    Orient.selectYes ((selectEq _ _).eqTrans hit) (.refl _)
  exact e.symmEq.eqTrans h

def give (h : Proof Δ (.imp (applies x) (Entries.valid op s x))) :
    Proof Δ (Entries.valid (filter op) s x) := by
  refine Orient.split (applies x) (Orient.selectYes ((selectEq _ _).eqTrans assumeEq)
    (.impElim (PRA.under _ h) assumeEq)) ?_
  refine Orient.selectNo (.impIntro ?_) (oneEq _)
  exact .impElim (.logical (.premise (.succ .zero))) ((selectEq x s).symmEq.eqTrans assumeEq)

def admit (h : Proof Δ (Entries.valid op s x)) :
    Proof Δ (Entries.valid (filter op) s x) :=
  give (.impIntro (PRA.under _ h))

/-- Apply an existing log-preservation proof to the single selected row.
The original index stays inside the row throughout. -/
def move (old : Proof Δ (Entries.allAt (filter op) log s))
    (step : ∀ {Γ : List (Formula n)} {g : Term n},
      Proof Γ (Entries.allAt op g s) → Proof Γ (Entries.allAt op g t)) :
    Proof Δ (Entries.allAt (filter op) log t) := by
  refine Entries.move old ?_
  intro Γ x h
  have one := read (PRA.under (applies x) h) assumeEq
  exact give (.impIntro (Entries.get (step (Entries.append (Entries.nil _ _) one)) (Birth.last _ _)))

def valid (N s labels log : Term n) :=
  Formula.conj (Entries.allAt (filter Support.Check.inspect) log (pair N (fst s)))
    (Entries.allAt (filter Support.Check.Origin.inspect) log (pair N labels))

def initial (N s labels : Term n) : Proof Δ (valid N s labels .zero) :=
  .conjIntro (Entries.nil _ _) (Entries.nil _ _)

def advance (pages : Extends (fst s) (fst t)) (tape : Extends labels next)
    (old : Proof Δ (valid N s labels log)) : Proof Δ (valid N t next log) :=
  .conjIntro (move (.conjLeft old) (fun h => Support.Check.advance h pages))
    (move (.conjRight old) (fun h => Support.Check.Origin.advance h tape))

def draw (x k : Term n) (tape : Extends labels next) (old : Proof Δ (valid N s labels log)) :
    Proof Δ (valid N (output N s x k) next log) :=
  advance (fun h => Birth.outputPage N x k h) tape old

def trip (a d u v j z : Term n) (old : Proof Δ (valid N s labels log)) :
    Proof Δ (valid N (result s a d u v j z) labels log) :=
  advance (fun h => (mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans h) (fun h => h) old

def append (old : Proof Δ (valid N s labels log))
    (pages : Proof Δ (Support.Check.condition N (fst s) u l w))
    (origin : Proof Δ (Support.Check.Origin.check N labels f l w ctx xs ann refs)) :
    Proof Δ (valid N s labels (snoc log (Mixed.item k f j v pc l w u ctx xs ann refs))) :=
  .conjIntro (Entries.append (.conjLeft old) (admit (Support.Check.encode _ _ _ _ _ _ _ _ _ pages)))
    (Entries.append (.conjRight old) (admit (Support.Check.Origin.encode _ _ _ _ _ origin)))

def skip (old : Proof Δ (valid N s labels log)) (no : Proof Δ (applies x).neg) :
    Proof Δ (valid N s labels (snoc log x)) :=
  .conjIntro (Entries.append (.conjLeft old)
    (give (.impIntro (.absurd (.impElim (PRA.under _ no) assumeEq)))))
    (Entries.append (.conjRight old)
      (give (.impIntro (.absurd (.impElim (PRA.under _ no) assumeEq)))))

end SetLog
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
