import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryMapped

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

namespace Seal.Clear
open Annotation (origin counter)

def check : Program 2 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let label := L (R (R (.proj 0)))
  let last := R (R (R label))
  let page := L (L (R (R (R (.proj 0)))))
  Internal.gate (ifZero.apply₃ (L last) (.zero 2) (R (R (R page)))) (.zero 2) (constNat 2 1)

def archive (log : Term n) := Entries.allAt check log .zero
def emptyAt (l u : Term n) :=
  Formula.eq (.ternary .ifZero l .zero (snd (snd (snd u)))) .zero

def test (k f j v pc l w u ctx xs a refs : Term n) :
    let x := Mixed.item k f j v pc l w u ctx xs a refs
    Tests Δ (Fin.cases x (Fin.cases .zero Fin.elim0)) check (emptyAt l u) := by
  let x := Mixed.item k f j v pc l w u ctx xs a refs
  let ys : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have id := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys id).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  have addr := (unaryComp .leftCode _ ys p3).eqTrans (pairFields.left _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have page := (unaryComp .leftCode _ ys entry).eqTrans (pairFields.left _ _)
  have ptr := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys page))
  have z : Proof Δ (.eq (.app (.zero 2) ys) .zero) := .equation (.zero ys)
  have val := ternaryComp .ifZero _ _ _ ys addr z ptr
  exact ⟨fun h => gateIntro val z h (oneEq _),fun h => .conjLeft (gateElim val z h)⟩

def state (s log : Term n) := Formula.conj (.eq (pin s) .zero) (archive log)

def seed (N : Term n) : Proof Δ (state (Anchor.initial N) .zero) :=
  .conjIntro ((mapOne .rightCode ((mapOne .rightCode (Anchor.seedRest N)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.right _ _)) (Entries.nil _ _)

def draw (N x k : Term n) (old : Proof Δ (state s log)) (room : Proof Δ (Reindex.room s)) :
    Proof Δ (state (output N s x k) log) :=
  .conjIntro ((mapOne .rightCode (Birth.decrement N x k (Birth.notLast room))).eqTrans
    ((pairFields.right _ _).eqTrans (.conjLeft old))) (.conjRight old)

def cut (N g pc xs ann refs : Term n) (old : Proof Δ (state s log)) (room : Proof Δ (Reindex.room s)) :
    Proof Δ (state (Exit.dst N s g) (Links.add N s g f ctx pc w xs l ann refs log)) := by
  have page := (mapOne .rightCode (Exit.cutPage N g room)).eqTrans
    ((pairFields.right _ _).eqTrans (Proof.conjLeft old))
  have recd : Proof Δ (emptyAt l (Exit.page N s g)) :=
    (mapThree .ifZero (.refl _) (.refl _) page).eqTrans (Orient.split (.eq l .zero)
      ((mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
      (Mixed.selectLive _ _ (branchAssumption _)))
  exact .conjIntro (.conjLeft (draw N (Anchor.index s g) (.numeral 2) old room))
    (Entries.append (.conjRight old) ((test _ _ _ _ _ _ _ _ _ _ _ _).intro recd))

def special (f j v pc w u ctx xs ann refs : Term n) (old : Proof Δ (archive log)) :
    Proof Δ (archive (Mixed.insert log f j v pc w u ctx xs ann refs)) :=
  Entries.append old ((test _ _ _ _ _ _ _ _ _ _ _ _).intro (zeroBranch _ _))

def fetch (s : Term n) (old : Proof Δ (archive log)) (hit : Proof Δ (pointsTo log (size log) f t r))
    (nz : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (state (Mixed.boardFor s t) log) := by
  have raw := Entries.get old (Proof.conjLeft (Proof.conjRight hit))
  have e := (test (Links.number r) (sourceF r) (origin t) (Annotation.pivot t) (counter t)
    (Annotation.left t) (Annotation.frame t) (Annotation.page t) (Links.context r)
    (Annotation.deps t) (notes r) (children r)).elim raw
  exact .conjIntro ((mapOne .rightCode (Exit.restoredControls _ _ _ _ _ _ _)).eqTrans
    ((Mixed.selectLive _ _ nz).symmEq.eqTrans e)) old

end Seal.Clear
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
