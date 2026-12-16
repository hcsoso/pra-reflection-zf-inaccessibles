import TimeTravelZF.TripAgreementProofTreeDepthLedgerDown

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

def targetLive (w j i : Term n) (h : Proof Δ (validAt (count s) (Facts.pt w i))) :
    Proof Δ (validAt (count s) (Facts.pt (Env.extended false w j) (plus i .one))) := by
  have e := Proof.conjLeft (Env.extendEq (Δ := Δ) false w j)
  have succ : Proof Δ (.eq (plus i .one) (.unary .succ i)) :=
    (addSucc i .zero).eqTrans (mapOne .succ (addZero _))
  have old := (mapTwo getDefault e succ).eqTrans (Env.next _ _ _)
  exact replaceBound (.refl _) (mapOne .succ old.symmEq) h

def memberEntry (pos : Proof Δ (validAt (count s) (Facts.pt w j)))
    (h : Proof Δ (Member.valid labels s (Facts.pt w i) (Facts.pt w j) x)) :
    Proof Δ (Facts.entry labels s w (joinCode 1 i j) x) := by
  have l := mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (leftField 1 i j).symmEq
  have r := mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (rightField 1 i j).symmEq
  exact .conjIntro (inactive (by decide)) <| .conjIntro (.impIntro (PRA.under _ (.conjIntro
    (replaceBound (.refl _) (mapOne .succ r) pos) (Facts.changeMember l r h))))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide))))

def body {a : Num} (arg : Term n) (w j i : Term n)
    (pos : Proof Δ (validAt (count s) (Facts.pt w i)))
    (h : Proof Δ (pairAt labels s (Env.extended false w j) i (Truth.value w a) x y)) :
    let v := Env.extended false w j
    let f := joinCode 1 .zero (plus i .one)
    let g := joinCode 5 (val (num a)) .zero
    Proof Δ (TreeCheck.ok labels s (node (header (Row.supply i (val (num a))) arg w .zero)
      (pairProof v f g x y (atom v f x) (atom v g y)) .zero)) := by
  have numEq := (Env.numberEq (Δ := Δ) (Env.extended false w j) (val (num a))).eqTrans
    ((mapTwo numberValue (.refl _) (Proof.conjRight (Env.extendEq false w j))).eqTrans
      (Env.numberEq _ _).symmEq)
  exact TreeCheck.object (TreeCheck.combine
    (TreeCheck.leaf (by decide) (memberEntry (targetLive w j i pos) (.conjLeft h)))
    (TreeCheck.leaf (by decide) (Facts.rowAt (a := a) (.refl _)
      (Subject.change (.refl _) (.refl _) numEq.symmEq (.conjRight h)))))

def smaller {a b : Num} (checked : Proof Δ (Truth.checked w ctx xs cs))
    (same : Builds Δ (Encode.env Γ) ctx) (hit : F.lt b a ∈ Γ)
    (top : Proof Δ (Subject.valid labels s (Facts.pt w i) x (Truth.value w a))) :
    Proof Δ (TreeCheck.ok labels s (Row.smallerTree w i (val (num b)) (Truth.value w b) x)) :=
  body (a := b) _ _ _ _ (.conjLeft (.conjRight top)) (upBody checked same hit top)

def issued {a : Num} (N x : Term n) (sync : Proof Δ (.eq (size labels) (Support.clock s)))
    (top : Proof Δ (Facts.supply labels s (Facts.pt w i))) :
    let k := Truth.value w a
    let l := Term.unary .succ k
    Proof Δ (TreeCheck.ok (supplyLabels labels l) (output N s (Bank.base x) l)
      (Bank.bodyTree w i (val (num a)) (count s) k x)) := by
  let k := Truth.value w a
  let l := Term.unary .succ k
  have pos := Birth.outputBase N (Bank.base x) l (Proof.conjLeft top)
  have tag := extendTag (supplyExtends labels l) (moveTag
    (draw N (Bank.base x) l (Proof.conjLeft top)) (Proof.conjRight top))
  have path := Subject.issue N (Bank.base x) k sync
  have mem := Member.introduce (issue tag (bankEdge (headEq _ _))) (Payload.pack (Bank.owner x) path)
  exact body (a := a) _ w _ i pos (bind w (.conjIntro mem path))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
