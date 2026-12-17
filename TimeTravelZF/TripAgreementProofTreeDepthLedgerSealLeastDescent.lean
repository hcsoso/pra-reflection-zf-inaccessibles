import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastCatalog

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

namespace Minimum.Reply
open Seal Build
variable {tape arg out : Term n}

def receiveDrawing (A : F)
    (matchAt : Proof Δ (Gate.matchesRow A f w ctx))
    (rows : Proof Δ (Context.checks N p s log w (push f ctx) (push x xs) (push c cs)))
    (active : Proof Δ (Full.active labels tape N p s log stack trees (push f ctx) (push x xs) (push c cs))) :
    Proof Δ (drawingOK labels tape s (Reframe.run (frame (base w) (indexOf w)) c)) := by
  have aligned := Context.reframe (owner A matchAt) rows
  have usable := Context.take (Inputs.change (Proof.conjLeft matchAt) (.refl _) (.refl _) (front aligned))
  have prior := Proof.conjLeft usable
  have left := Proof.conjLeft active
  have P := front (Physical.State.active (Proof.conjLeft (Proof.conjRight (Proof.conjLeft left))))
  have T := front (Seal.State.active (Proof.conjLeft (Proof.conjRight left)))
  have G := front (Geometry.State.active (.conjRight (Proof.conjRight active)))
  exact .conjIntro (ReframeCheck.physical prior ((Physical.testEq _ _ _ _).symmEq.eqTrans P))
    (.conjIntro (ReframeCheck.seals prior ((Seal.Tree.testEq _ _ _ _ _ _ _).symmEq.eqTrans T))
      (Geometry.rebind prior ((Geometry.testEq _ _ _ _ _).symmEq.eqTrans G)))

def descendDrawing (A : F)
    (h : Proof Δ (checked labels N p s log (frame w j) (question A) x c))
    (drawn : Proof Δ (drawingOK labels tape s c)) :
    Proof Δ (drawingOK labels tape s (answer A w x c)) := by
  have src := Proof.conjLeft h
  have body := Proof.conjRight (ProofTree.number src)
  have e := NumericLift.pairEq (Δ := Δ) (.lt (.var 0) (.var 1)) (A.substN (Aux.under nextVar))
  have tree := relabel (.refl _) e (.refl _) body
  have kids := Proof.conjRight (ProofTree.split tree)
  have r := relabel (.refl _) (pairFields.right _ _) (.refl _) (Proof.conjRight kids)
  have phys := Physical.split tree (Physical.unpackNumber src (Proof.conjLeft drawn))
  have trace := Seal.Tree.split tree (Seal.Tree.unpackNumber src (Proof.conjLeft (Proof.conjRight drawn)))
  have geo := Geometry.split tree (Geometry.unpackNumber src (Proof.conjRight (Proof.conjRight drawn)))
  have eq := NumericLift.extendObjects true (lhs x) (Proof.conjLeft (Env.extendEq (Δ := Δ) true w j))
  have P := Edges.numbers (N := N) (p := p) (s := s) (log := log)
    (x := rhs (rhs x)) (c := rhs (lhs c)) A (Aux.under nextVar) Signed.Term.var eq
  have T := Marks.numbers (labels := labels) (tape := tape) (bound := size tape)
    (N := N) (p := p) (s := s) (log := log)
    (x := rhs (rhs x)) (c := rhs (lhs c)) A (Aux.under nextVar) Signed.Term.var eq
  have G := GeometrySlots.numbers (labels := labels) (N := N) (p := p) (s := s) (log := log)
    (x := rhs (rhs x)) (c := rhs (lhs c)) A (Aux.under nextVar) Signed.Term.var eq
  rw [subN_id] at P T G
  exact .conjIntro (P r (.conjRight phys)) (.conjIntro (T r (.conjRight trace)) (G r (.conjRight geo)))

end Minimum.Reply
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
