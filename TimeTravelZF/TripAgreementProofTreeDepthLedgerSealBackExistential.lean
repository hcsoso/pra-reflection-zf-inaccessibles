import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackAnswer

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

open Support.Check.Origin (Answer colHole colMatrix)
open Support.Check.Scope (argsOf bodyOf)
open Annotation (origin)

def answerTree (N s t x out : Term n) :=
  let w := Annotation.frame t
  let q := rep w
  let v := restored N s t
  combinedTree (recipient v q (lhs x) (argsOf w)) (newWitness q x) (matrixOf w)
    (roofProof v q) (newProof q x) (matrixAt N s t x out)

def recipientPoints (v q i j h : Term n) :
    let w := Env.extended false (recipient v q i h) j
    Proof Δ (.conj (.eq (Facts.pt w .zero) j) (.eq (Facts.pt w (.numeral 2)) (roofSlot v q))) := by
  have base := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (recipient v q i h)))
  have eq := (Proof.conjLeft (Env.extendEq (Δ := Δ) false (recipient v q i h) j)).eqTrans
    (mapTwo .nodeCode (.refl _) base)
  exact .conjIntro ((Env.readMap eq .zero).eqTrans (Env.first _ _))
    ((Env.readMap eq (.numeral 2)).eqTrans ((Env.next _ _ .one).eqTrans
      ((Env.next _ _ .zero).eqTrans (Env.first _ _))))

def existential (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 5))
    (data : Answer Δ ((source driver).budget p) s (sourceF r) t r
      (colHole (fst (bodyOf (Annotation.frame t))) (snd (bodyOf (Annotation.frame t))))
      (snd (bodyOf (Annotation.frame t))) .one)
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (parts : Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out 5)) :
    let N := (source driver).budget p
    let w := Annotation.frame t
    let q := rep w
    let x := Cert.sent (origin t) arg
    let v := restored N s t
    let frame := recipient v q (lhs x) (argsOf w)
    Proof Δ (evidenceAt (blank labels) (blank tape) N p (finalBoard N g s t) log frame
      (crossTarget w) (collected v q x) (answerTree N s t x out)) := by
  let N := (source driver).budget p
  let x := Cert.sent (origin t) arg
  let w := Annotation.frame t
  let q := rep w
  let v := restored N s t
  let a := priorPoint N q (Exit.key w)
  let d := Birth.mark N (originAt N v (seedAt N g s t))
  have matrix := restoredMatrix old tag data full parts
  have prior := restoredArchives data full
  have kept := preserved (historyAfter g t) a d a (.unary .pred q) q prior.frozen.pagesOk
    (Proof.conjRight matrix)
  have member := crossMember (labels := blank labels) (tape := blank tape)
    (seedAt N g s t) (Proof.conjLeft matrix)
    (Denials.prefixSlot _ _ _ _ _ _ data.page.dots.before)
  have points := recipientPoints (Δ := Δ) v q (lhs x) (newWitness q x) (argsOf w)
  have self := tripDiagonal _ _ _ _ _ _ _ (Proof.conjLeft member.edge)
  exact assembleAnswer self (member.move (Proof.conjLeft points).symmEq (Proof.conjRight points).symmEq) kept

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
