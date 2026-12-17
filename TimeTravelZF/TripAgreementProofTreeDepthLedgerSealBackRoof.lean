import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackCrossInvoke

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

def fromPast (a d v j : Term n) (pos : Proof Δ (validAt (width u) i))
    (roof : Proof Δ (validAt (count s) q)) :
    Proof Δ (boundedEdge (result s a d u v j q) i (plus (width u) q)) := by
  have l := oldBound s pos
  have r := Grid.offset (width u) roof
  have eq := (countTrip (Δ := Δ) s a d u v j q).symmEq
  exact .conjIntro (replaceBound eq (.refl _) l) (.conjIntro (replaceBound eq (.refl _) r)
    (pasteEdge a d v j l r (catRight _ (columnMem _ (indexMem pos)))))

def singletonRoof (edge : Proof Δ (boundedEdge s i j))
    (roof : Proof Δ (.eq (flagAt s j) .one)) :
    Regular.Evidence Δ labels tape s i j (tagTerm 1 (push j .zero)) := by
  have pos := Proof.conjLeft (Proof.conjRight edge)
  have slots := Row.certify (Env.extend pos (Env.emptyLive
    (extendBound pos (incBound (fitOfGap (zeroAdd _))))))
  exact ⟨Atomic.ofMember slots,Member.covered roof,edge,
    .impIntro (.absurd (.impElim (.succNotZero .zero) ((PRA.under _ roof.symmEq).eqTrans assumeEq))),
    .impIntro (.absurd (.impElim (.succNotZero .zero) ((PRA.under _ roof.symmEq).eqTrans assumeEq)))⟩

def crossMember (x : Term n) (pos : Proof Δ (validAt (count s) i))
    (upper : Proof Δ (Travel.slot (dots s) q (Support.point N q k .one))) :
    let y := plus (offset s) q
    Regular.Evidence Δ labels tape (crossed N s x q k) i y (tagTerm 1 (push y .zero)) := by
  let a := priorPoint N q k
  let d := Birth.mark N (originAt N s x)
  let u := Support.marked N s x
  let l := Term.unary .pred q
  have live := Birth.outputSlot N x (.numeral 2) upper
  have saved := inside (Support.onMarked N x (Inputs.available pos))
  have edge := fromPast a d a l saved (inside live)
  have same := Ledger.trip a d u a l q (inside live)
  have flag := (Proof.conjLeft same).symmEq.eqTrans
    ((mapOne .leftCode (Inputs.value live)).eqTrans (pairFields.left _ _))
  have eq := mapTwo .add (crossWidth (Δ := Δ) N s x) (.refl q)
  have name := mapOne .leftCode (mapTwo getDefault (Proof.refl (dots (crossed N s x q k))) eq.symmEq)
  exact singletonRoof (TriggerDraw.shiftEdge (.refl _) eq edge) (name.eqTrans flag)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
