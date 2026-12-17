import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackPositive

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

open Annotation (origin)
variable {key images : Term n}

def copyEvidence (inv : Proof Δ (invariantAt N p s log key t h v images y f g x c))
    (auth : Proof Δ (Path.Copy.authorized N p s key t))
    (board : Proof Δ (Color.Checked.state s))
    (dst : Proof Δ (Color.coherent (Mixed.boardFor s t)))
    (old : Proof Δ (evidenceAt labels tape N p s log y g x c)) :
    Proof Δ (evidenceAt labels tape N p (Mixed.boardFor s t) log v f (Cert.sent (origin t) x)
      (Path.Copy.rebuildAt t v f x c h images y g)) := by
  have checked := Proof.conjLeft old
  have aux := Proof.conjRight checked
  have facts := Proof.conjRight (Proof.conjRight aux)
  have drawn := Proof.conjRight old
  have trace := Proof.conjLeft (Proof.conjRight drawn)
  have geo := Proof.conjRight (Proof.conjRight drawn)
  have permitAll : Proof Δ (Path.LedgerCopy.authorized N p s key t) :=
    .conjIntro auth (.conjIntro board dst)
  have copy := Path.Copy.rebuildCertified inv auth
  have safe := Proof.impElim (Proof.conjRight copy) (Proof.conjLeft aux)
  have same := Proof.conjRight (Proof.conjRight inv)
  have deep := Deep.CompareTrees.preserve (send := true) (k := origin t)
    (Proof.conjLeft checked) (Proof.conjLeft copy) (Proof.conjLeft same) (Proof.conjRight same)
    (.refl _) (Proof.conjLeft (Proof.conjRight aux))
  have rows := Path.LedgerCopy.rebuild inv permitAll facts
  have phys := Path.PhysicalCopy.rebuild inv (.conjIntro auth board) (Proof.conjLeft drawn)
  have prior : Proof Δ (Path.SealCopy.sourceOk (Path.SealCopy.bundleAt labels tape (size tape)) s c) :=
    .conjIntro ((mapTwo (paramCourse TreeCheck.step) (.refl c)
      (mapTwo .pairCode (pairFields.left _ _) (.refl _))).eqTrans facts)
      ((mapTwo (paramCourse Tree.step) (.refl c) (Path.SealCopy.paramsEq _ _ _ _)).eqTrans trace)
  have stamp := (mapTwo (paramCourse Tree.step) (Proof.refl _)
    (Path.SealCopy.paramsEq _ _ _ _).symmEq).eqTrans (Path.SealCopy.rebuild inv permitAll prior)
  have position := Path.GeometryCopy.rebuild inv permitAll
    (.conjIntro facts (.conjIntro (.conjLeft aux) geo))
  exact .conjIntro (.conjIntro (.conjLeft copy) (.conjIntro safe (.conjIntro deep rows)))
    (.conjIntro phys (.conjIntro stamp position))

def moveEvidence (eq : Proof Δ (.eq s t)) (code : Proof Δ (.eq x z))
    (old : Proof Δ (evidenceAt labels tape N p s log y f x c)) :
    Proof Δ (evidenceAt labels tape N p t log y f z c) := by
  have aux := Proof.conjRight (Proof.conjLeft old)
  have drawn := Proof.conjRight old
  have rel := ProofTree.relabel (.refl _) (.refl _) code (Proof.conjLeft (Proof.conjLeft old))
  have cfg := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl p)
    (mapTwo .pairCode eq.symmEq (Proof.refl log)))
  have row := mapTwo .pairCode (Proof.refl labels) eq.symmEq
  have book := mapTwo .pairCode (Proof.refl (pair labels tape))
    (mapTwo .pairCode (Proof.refl (size tape)) eq.symmEq)
  exact .conjIntro
    (.conjIntro (.conjIntro (.conjLeft rel)
      ((mapTwo (paramCourse ProofTree.step) (.refl c) cfg).eqTrans (.conjRight rel)))
      (.conjIntro ((mapTwo (paramCourse Inspect.step) (.refl c) eq.symmEq).eqTrans (.conjLeft aux))
        (.conjIntro (.conjLeft (.conjRight aux))
          ((mapTwo (paramCourse TreeCheck.step) (.refl c) row).eqTrans (.conjRight (.conjRight aux))))))
    (.conjIntro ((mapTwo (paramCourse Physical.step) (.refl c) eq.symmEq).eqTrans (.conjLeft drawn))
      (.conjIntro ((mapTwo (paramCourse Tree.step) (.refl c) book).eqTrans (.conjLeft (.conjRight drawn)))
        ((mapTwo (paramCourse Geometry.step) (.refl c) row).eqTrans (.conjRight (.conjRight drawn)))))

def completeMiddle (src : Support.Evidence Δ N s q k b u)
    (board : Proof Δ (Color.Checked.state s)) (paid : Proof Δ (Internal.lower N (required key)))
    (inv : Proof Δ (invariantAt N p s log key (indexNote N q k u)
      (push .zero (push q h)) (copiedEnv q h (lhs x)) (push (lhs x) (push q h))
      y f f (lhs (rhs (rhs x))) c))
    (old : Proof Δ (evidenceAt labels tape N p s log y f (lhs (rhs (rhs x))) c)) :
    Proof Δ (evidenceAt labels tape N p (destination N s q k u) log (copiedEnv q h (lhs x)) f
      (yes q x) (copiedTree N q k u h f y x c)) := by
  have auth := permit (p := p) src (Color.Checked.read (.conjRight board)) paid
  have next := Proof.conjRight (legal src (extendBound paid (Denials.positive _)) board)
  have eq := indexBoard (Δ := Δ) N s q k u
  have dst := Color.move eq (Color.Checked.coherentAt next)
  exact moveEvidence eq (indexYes _ _ _ _ _) (copyEvidence inv auth board dst old)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
