import TimeTravelZF.TripAgreementProofTreeDepthLedgerRoute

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
variable {idx o : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Facts
open Cert.Vault.Correspondence (agreement)
open Color.Checked (state)
open Annotation (origin)

def receive (old : Proof Δ (state s)) (dst : Proof Δ (Color.coherent (Mixed.boardFor s t)))
    (r : Proof Δ (ObjectWalk.Nested.route s t h (Env.obj v) m (Env.obj w) f g))
    (num : Proof Δ (agreement w v g f))
    (e : Proof Δ (.eq (.binary sendCode x (width (Annotation.page t))) y))
    (ok : Proof Δ (entry labels s w g x)) :
    Proof Δ (entry labels (Mixed.boardFor s t) v f y) := by
  have head := Proof.conjLeft (ObjectWalk.expose (Proof.conjLeft (Proof.conjRight r)))
  have prior := Proof.conjRight ok
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd f) (.numeral 0)
    have tag : Proof (P :: Δ) P := assumeEq
    have prev := Proof.impElim (PRA.under P (Proof.conjLeft ok)) ((PRA.under P head.symmEq).eqTrans tag)
    have pts := routePair (idx := 0) (by decide) (PRA.under P old) (PRA.under P r) tag
    have l := Color.agree (PRA.under P dst) (Proof.conjLeft pts)
    have d := Color.agree (PRA.under P dst) (Proof.conjRight pts)
    exact transportEq (transitive (Ledger.trip _ _ _ _ _ _ (.conjLeft prev)) (reverse l))
      (transitive (Ledger.trip _ _ _ _ _ _ (.conjLeft (.conjRight prev))) (reverse d))
      (.conjLeft (.conjLeft pts)) (.conjLeft (.conjRight pts)) prev
  · let P := Formula.eq (hd f) (.numeral 1)
    have tag : Proof (P :: Δ) P := assumeEq
    have prev := Proof.impElim (PRA.under P (Proof.conjLeft prior)) ((PRA.under P head.symmEq).eqTrans tag)
    have pts := routePair (idx := 1) (by decide) (PRA.under P old) (PRA.under P r) tag
    have left := Proof.conjLeft pts
    have right := Proof.conjRight pts
    have move := Member.paste (Annotation.keyData t) (Annotation.markData t) (Annotation.page t)
      (Annotation.pivot t) (origin t) (Annotation.markDot t) (Proof.conjLeft prev) (Proof.conjRight prev)
    exact .conjIntro (.conjLeft right) (Member.rewrite (PRA.under P e)
      (Member.subject (.conjLeft left) (Color.agree (PRA.under P dst) left)
        (Member.target (reverse (Color.agree (PRA.under P dst) right)) move)))
  · let P := Formula.eq (hd f) (.numeral 3)
    have tag : Proof (P :: Δ) P := assumeEq
    have prev := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight prior)))
      ((PRA.under P head.symmEq).eqTrans tag)
    have pt := routeSingle (idx := 3) (by decide) (by decide) (PRA.under P old) (PRA.under P r) tag
    have back := transitive (Color.agree (PRA.under P dst) pt)
      (reverse (Ledger.trip _ _ _ _ _ _ (Proof.conjLeft prev)))
    exact .conjIntro (.conjLeft pt) ((Proof.conjLeft back).eqTrans (.conjRight prev))
  · let P := Formula.eq (hd f) (.numeral 4)
    have tag : Proof (P :: Δ) P := assumeEq
    have prev := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight (Proof.conjRight prior))))
      ((PRA.under P head.symmEq).eqTrans tag)
    have pt := routeSingle (idx := 4) (by decide) (by decide) (PRA.under P old) (PRA.under P r) tag
    exact .conjIntro (.conjLeft pt) (moveTag (transitive (Ledger.trip _ _ _ _ _ _ (.conjLeft prev))
      (reverse (Color.agree (PRA.under P dst) pt))) (.conjRight prev))
  · let P := Formula.eq (hd f) (.numeral 5)
    have tag : Proof (P :: Δ) P := assumeEq
    have prev := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight (Proof.conjRight prior))))
      ((PRA.under P head.symmEq).eqTrans tag)
    have pt := routeRow (PRA.under P old) (PRA.under P r) tag
    exact Subject.change (.refl _) (PRA.under P e) (PRA.under P (tailEqOf (tailEqOf num)))
      (Subject.replace (.conjLeft pt) (Color.agree (PRA.under P dst) pt)
        (Subject.paste _ _ _ _ _ _ prev))
end Facts

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
