import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackGap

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

open Support.Check.Origin (colMatrix unbind)
open Annotation (origin)
open Support (inc)
variable {ps key : Term n}

def unpackEvidence (data : Proof Δ (evidenceAt labels tape N p s log y (tagTerm 10 f) x c)) :
    Proof Δ (evidenceAt labels tape N p s log (Env.extended false y (lhs x)) f (rhs x) (lhs c)) := by
  have proof := Proof.conjLeft (Proof.conjLeft data)
  have drawing := Proof.conjRight data
  have other := Proof.conjRight drawing
  have arg := Proof.conjRight (Proof.conjRight (SetLog.unpack
    (.conjIntro (Proof.conjLeft data) (Proof.conjLeft drawing))))
  exact .conjIntro (.conjLeft arg) (.conjIntro (.conjRight arg)
    (.conjIntro (Tree.unpackObject proof (.conjLeft other)) (Geometry.unpackObject proof (.conjRight other))))

def matrixFrame (v q i j ps : Term n) :=
  Env.extended false (recipient v q i ps) (plus (shift q) j)

def matrixTree (N s q k u ps i j y f x c : Term n) :=
  let v := destination N s q k u
  Path.Copy.rebuildAt (indexNote N q k u) (matrixFrame v q i j ps) f x c
    (push .zero (push .zero (push .zero ps))) (push j (push i (push (roofSlot s q) ps))) y f

def matrixCopy (src : Support.Evidence Δ N s q k .one u)
    (board : Proof Δ (Color.Checked.state s))
    (early : Proof Δ (Env.live q ps)) (fit : Proof Δ (fitsAt (inc (inc (size ps))) c))
    (obj : Proof Δ (.eq (Env.obj y) (push i (push q ps)))) (num : Proof Δ (.eq (Env.nums y) .zero))
    (self : Proof Δ (agrees s i i))
    (paid : Proof Δ (Internal.lower N (required key)))
    (bd : Proof Δ (Internal.lower (Denials.rank key) (Denials.rank (tagTerm 10 (colMatrix c)))))
    (data : Proof Δ (evidenceAt labels tape N p s log y (tagTerm 10 (colMatrix c)) x a)) :
    let j := lhs x
    let v := destination N s q k u
    let z := matrixTree N s q k u ps i j (Env.extended false y j) (colMatrix c) (rhs x) (lhs a)
    Proof Δ (evidenceAt labels tape N p v log (matrixFrame v q i j ps) (colMatrix c)
      (.binary sendCode (rhs x) (shift q)) z) := by
  let v := destination N s q k u
  let j := lhs x
  have body := unpackEvidence data
  have wit := Proof.conjLeft (Proof.conjRight (ProofTree.object (.conjLeft (.conjLeft data))))
  have rows := selfRows board (Env.enlarge early (extendBound (inside src.now) (fitOfGap (one q))))
  have old := Env.extendEq (Δ := Δ) false y j
  have more := Env.extendEq (Δ := Δ) false (recipient v q i ps) (plus (shift q) j)
  have base := Env.unpack (Proof.refl (Δ := Δ) (recipient v q i ps))
  have nums := ((Proof.conjRight old).eqTrans num).eqTrans
    ((Proof.conjRight more).eqTrans (Proof.conjRight base)).symmEq
  have objects := (Proof.conjLeft old).eqTrans (mapTwo .nodeCode (.refl _) obj)
  have joint := ObjectWalk.Reverse.resetRight objects (skipRoof (roofSlot s q) q rows fit self wit)
  have ready := openedAtRoof i j src board early
  have auth := permit (p := p) src (Color.Checked.read (.conjRight board)) paid
  have next := Proof.conjRight (legal src (extendBound paid (Denials.positive _)) board)
  have eq := indexBoard (Δ := Δ) N s q k u
  have dst := Color.move eq (Color.Checked.coherentAt next)
  have inv : Proof Δ (invariantAt N p s log key (indexNote N q k u)
      (push .zero (push .zero (push .zero ps))) (matrixFrame v q i j ps)
      (push j (push i (push (roofSlot s q) ps))) (Env.extended false y j)
      (colMatrix c) (colMatrix c) (rhs x) (lhs a)) :=
    .conjIntro (.conjIntro (.conjLeft (.conjLeft body)) (.conjIntro ready joint))
      (.conjIntro (unbind bd) (.conjIntro (Links.formulaEq (.refl _))
        (mapTwo (Library.Partial.Walk.run true) (.refl _) nums)))
  exact moveEvidence eq (mapTwo sendCode (.refl _) (indexLength _ _ _ _))
    (copyEvidence inv auth board dst body)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
