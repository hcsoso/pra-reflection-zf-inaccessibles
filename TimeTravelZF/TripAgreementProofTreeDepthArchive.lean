import TimeTravelZF.TripAgreementProofTreeDepthDispatch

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
variable {gate : Program 1}

/-- The zero branch is checked separately by the special instruction gate. -/
def inspect : Program 2 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let label := L (R (R (.proj 0)))
  let last := R (R (R label))
  let count := Lists.size.apply₁ (L (bindings.apply₁ (R last)))
  ifZero.apply₃ (L last) (constNat 2 1) (program.apply₃ (L last) count (.zero 2))

def archive (log : Term n) := Entries.allAt inspect log .zero

def equation (k f j v pc l w u ctx xs a refs : Term n) :
    let x := Mixed.item k f j v pc l w u ctx xs a refs
    Proof Δ (.eq (.binary inspect x .zero)
      (.ternary .ifZero l .one (.ternary program l (size (Env.obj w)) .zero))) := by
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
  have len := unaryComp Lists.size _ ys (unaryComp .leftCode _ ys (unaryComp bindings _ ys fr))
  exact ternaryComp .ifZero _ _ _ ys addr (numeralEquation ys 1)
    (ternaryComp program _ _ (.zero 2) ys addr len (.equation (.zero ys)))

def sites (gate : Program 1) (log : Term n) := Formula.conj (Mixed.sites gate log) (archive log)

def empty (gate : Program 1) : Proof Δ (sites gate .zero) :=
  .conjIntro (Entries.nil _ _) (Entries.nil _ _)

def cut (N s g pc xs ann refs : Term n) (old : Proof Δ (sites gate log))
    (left : Proof Δ (ready l (push f ctx) w)) :
    Proof Δ (sites gate (Links.add N s g f ctx pc w xs l ann refs log)) := by
  have check := forget left
  exact .conjIntro (Mixed.storeProof N s g pc w xs ann refs (.conjLeft old) check)
    (Entries.append (.conjRight old) ((equation _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      ((Mixed.selectLive _ _ (Cert.Vault.Special.checked check)).eqTrans (.conjRight left))))

def special (old : Proof Δ (sites gate log))
    (ok : Proof Δ (Mixed.guarded gate w (Mixed.item (size log) f j v pc .zero w u ctx xs ann refs))) :
    Proof Δ (sites gate (Mixed.insert log f j v pc w u ctx xs ann refs)) :=
  .conjIntro (Mixed.storeSpecial (.conjLeft old) ok)
    (Entries.append (.conjRight old) ((equation _ _ _ _ _ _ _ _ _ _ _ _).eqTrans (zeroBranch _ _)))

def fetch (old : Proof Δ (sites gate log)) (hit : Proof Δ (pointsTo log (size log) f t r))
    (nz : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (ready (Annotation.left t) (push (sourceF r) (Links.context r)) (Mixed.frameFor t)) := by
  have raw := Proof.impElim (Proof.conjRight (Mixed.fetch (Proof.conjLeft old) hit)) nz
  have read := Entries.get (Proof.conjRight old) (Proof.conjLeft (Proof.conjRight hit))
  have e := (equation (Links.number r) (sourceF r) (origin t) (Annotation.pivot t) (counter t)
    (Annotation.left t) (Annotation.frame t) (Annotation.page t) (Links.context r)
    (Annotation.deps t) (notes r) (children r)).symmEq.eqTrans read
  have len := mapOne Lists.size (Store.destinationObjects (Δ := Δ) (Annotation.left t)
    (counter t) (Annotation.frame t))
  exact .conjIntro (.conjLeft (recover raw)) ((mapThree program (.refl _) len (.refl _)).eqTrans
    ((Mixed.selectLive _ _ nz).symmEq.eqTrans e))
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
