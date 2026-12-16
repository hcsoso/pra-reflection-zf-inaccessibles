import TimeTravelZF.TripAgreementProofTreeStoreCompared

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

open Annotation (origin counter)
open Exit

/-- Ordinary saved frames must already be live at their original mark.
The zero address has no such requirement here. -/
def originCheck : Program 2 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let label := L (R (R (.proj 0)))
  let last := R (R (R label))
  let j := L label
  let d := Program.succ.apply₁ ((paramCourse Env.peakStep).apply₂
    (L (bindings.apply₁ (R last))) (.zero 2))
  Internal.gate (ifZero.apply₃ (L last) j (Program.add.apply₂ d (Program.sub.apply₂ j d))) j
    (constNat 2 1)

def origins (log : Term n) := Entries.allAt originCheck log .zero
def atOrigin (j l w : Term n) :=
  let d := Term.unary .succ (Env.peak (Env.obj w))
  Formula.eq (.ternary .ifZero l j (plus d (.binary .sub j d))) j

def testOrigin (k f j v pc l w u ctx xs a refs : Term n) :
    let x := Mixed.item k f j v pc l w u ctx xs a refs
    Tests Δ (Fin.cases x (Fin.cases .zero Fin.elim0)) originCheck (atOrigin j l w) := by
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
  have fr := (unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _)
  have mark := (unaryComp .leftCode _ ys id).eqTrans (pairFields.left _ _)
  have objs := unaryComp .leftCode _ ys (unaryComp bindings _ ys fr)
  have d := unaryComp .succ _ ys (binaryComp (paramCourse Env.peakStep) _ (.zero 2) ys objs
    (.equation (.zero ys)))
  have sum := binaryComp .add _ _ ys d (binaryComp .sub _ _ ys mark d)
  have val := ternaryComp .ifZero _ _ _ ys addr mark sum
  exact ⟨fun h => gateIntro val mark h (oneEq _),fun h => .conjLeft (gateElim val mark h)⟩

def originsEmpty : Proof Δ (origins .zero) := Entries.nil _ _

def originsCut (N s g pc xs ann refs : Term n) (old : Proof Δ (origins log))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (left : Proof Δ (ready l (push f ctx) w)) :
    Proof Δ (origins (Links.add N s g f ctx pc w xs l ann refs log)) := by
  have le := Env.enlarge live (fitOfGap (Exit.startEq N s g).symmEq)
  exact Entries.append old ((testOrigin _ _ _ _ _ _ _ _ _ _ _ _).intro
    ((Mixed.selectLive _ _ (Cert.Vault.Special.checked (forget left))).eqTrans le))

def originsSpecial (f j v pc w u ctx xs ann refs : Term n) (old : Proof Δ (origins log)) :
    Proof Δ (origins (Mixed.insert log f j v pc w u ctx xs ann refs)) :=
  Entries.append old ((testOrigin _ _ _ _ _ _ _ _ _ _ _ _).intro (zeroBranch _ _))

def originFetch (old : Proof Δ (origins log)) (hit : Proof Δ (pointsTo log (size log) f t r))
    (nz : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (Env.live (origin t) (Env.obj (Mixed.frameFor t))) := by
  have raw := Entries.get old (Proof.conjLeft (Proof.conjRight hit))
  have e := (testOrigin (Links.number r) (sourceF r) (origin t) (Annotation.pivot t) (counter t)
    (Annotation.left t) (Annotation.frame t) (Annotation.page t) (Links.context r)
    (Annotation.deps t) (notes r) (children r)).elim raw
  exact Env.liveMap (Store.destinationObjects _ _ _) ((Mixed.selectLive _ _ nz).symmEq.eqTrans e)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
