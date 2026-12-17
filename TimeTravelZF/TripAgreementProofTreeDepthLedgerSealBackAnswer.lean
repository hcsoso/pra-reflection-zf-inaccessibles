import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackThaw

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

def newWitness (q x : Term n) := plus (shift q) (lhs (supplied x))
def newProof (q x : Term n) := Term.binary sendCode (rhs (supplied x)) (shift q)
def roofProof (s q : Term n) := tagTerm 1 (push (roofSlot s q) .zero)
def roofFormula : Term n := joinCode 1 .zero (.numeral 2)
def matrixOf (w : Term n) := colMatrix (snd (bodyOf w))

def matrixAt (N s t x out : Term n) :=
  let w := Annotation.frame t
  let q := rep w
  matrixTree N (Mixed.boardFor s t) q (Exit.key w) (Support.Check.earlier s w) (argsOf w)
    (lhs x) (lhs (supplied x)) (Env.extended false (LeftPlan.envOf out x) (lhs (supplied x)))
    (matrixOf w) (rhs (supplied x)) (lhs (lhs (rhs (lhs out))))

def restoredMatrix (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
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
    let frame := matrixFrame v q (lhs x) (lhs (supplied x)) (argsOf w)
    Proof Δ (.conj (validAt (count v) (newWitness q x))
      (evidenceAt labels tape N p v log frame (matrixOf w) (newProof q x) (matrixAt N s t x out))) := by
  let N := (source driver).budget p
  let x := Cert.sent (origin t) arg
  let q := rep (Annotation.frame t)
  have board := LeftPlan.Pages.board (Proof.conjRight (Proof.conjRight (Proof.conjLeft full)))
  have shape := data.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight shape))
  have scope := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight form))) tag
  have early := Env.enlarge (Proof.conjLeft scope) (Transfer.predBound q)
  have env := LeftPlan.bindingsAt x shape old.zero (Proof.conjLeft parts)
  have self := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjRight parts)))
  have pos := Proof.conjRight (children old.back.data full data.source)
  have valid := ProofTree.object (Proof.conjLeft (Proof.conjLeft pos))
  have live := Proof.conjLeft (Proof.conjLeft (Proof.conjRight valid))
  have len := data.page.dots.width.eqTrans (twoEq _).symmEq
  have cnt : Proof Δ (.eq (count (restored N s t)) (plus (shift q) (count (Mixed.boardFor s t)))) :=
    (countTrip _ _ _ _ _ _ _).eqTrans (mapTwo .add len (.refl _))
  exact .conjIntro (replaceBound cnt.symmEq (.refl _) (Grid.offset _ live))
    (matrixCopy data.page.dots board early (.conjRight (.conjRight scope))
      (.conjLeft env) (.conjRight env) self data.paid (middleRank _ _ _) pos)

def combinedTree (w i f x y c : Term n) :=
  let F := tagTerm 10 (targetJoin roofFormula f)
  let X := tagTerm 3 (pair i (evidencePair x y))
  let z := Env.extended false w i
  node (header F X w .zero) (pairProof z roofFormula f x y (Depth.atom z roofFormula x) c) .zero

def assembleAnswer (self : Proof Δ (agrees s i i))
    (mem : Regular.Evidence Δ labels tape s (Facts.pt (Env.extended false w i) .zero)
      (Facts.pt (Env.extended false w i) (.numeral 2)) x)
    (body : Proof Δ (evidenceAt labels tape N p s log (Env.extended false w i) f y c)) :
    Proof Δ (evidenceAt labels tape N p s log w (tagTerm 10 (targetJoin roofFormula f))
      (tagTerm 3 (pair i (evidencePair x y))) (combinedTree w i f x y c)) := by
  have entry := Regular.Evidence.build N p log mem
  have tail := Proof.conjRight body
  have pair := TriggerDraw.join entry.proof (.conjIntro (Proof.conjLeft body) (Proof.conjLeft tail))
  have answer := TriggerDraw.witness self pair
  exact .conjIntro (.conjLeft answer) (.conjIntro (.conjRight answer) (.conjIntro
    (Tree.object (Tree.combine entry.record (.conjLeft (.conjRight tail))))
    (Geometry.object (Geometry.combine entry.geometry (.conjRight (.conjRight tail))))))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
