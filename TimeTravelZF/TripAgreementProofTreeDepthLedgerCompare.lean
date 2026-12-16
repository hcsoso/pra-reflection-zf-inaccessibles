import TimeTravelZF.TripAgreementProofTreeDepthLedgerFacts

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

namespace Facts
open Cert.Vault.Correspondence (agreement)

def transfer (board : Proof Δ (Color.coherent s))
    (cmp : Proof Δ (ObjectWalk.compare f g s (Env.obj w) (Env.obj v)))
    (num : Proof Δ (agreement w v f g)) (e : Proof Δ (.eq x y))
    (h : Proof Δ (entry labels s w f x)) : Proof Δ (entry labels s v g y) := by
  have head := Proof.conjLeft (ObjectWalk.expose cmp)
  have prior := Proof.conjRight h
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd g) (.numeral 0)
    have tag := (PRA.under P head).eqTrans assumeEq
    have old := Proof.impElim (PRA.under P (Proof.conjLeft h)) tag
    have pts := pairPoints (idx := 0) (by decide) (PRA.under P cmp) tag
    exact transportEq (Color.agree (PRA.under P board) (.conjLeft pts))
      (Color.agree (PRA.under P board) (.conjRight pts))
      (.conjLeft (.conjRight (.conjLeft pts))) (.conjLeft (.conjRight (.conjRight pts))) old
  · let P := Formula.eq (hd g) (.numeral 1)
    have tag := (PRA.under P head).eqTrans assumeEq
    have old := Proof.impElim (PRA.under P (Proof.conjLeft prior)) tag
    have pts := pairPoints (idx := 1) (by decide) (PRA.under P cmp) tag
    exact .conjIntro (.conjLeft (.conjRight (.conjRight pts)))
      (Member.rebind (PRA.under P board) (.conjLeft pts) (.conjRight pts) (PRA.under P e)
        (.conjRight old))
  · let P := Formula.eq (hd g) (.numeral 3)
    have tag := (PRA.under P head).eqTrans assumeEq
    have old := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight prior))) tag
    have pt := single (m := 3) (by decide) (by decide) (PRA.under P cmp) tag
    have rel := Color.agree (PRA.under P board) pt
    exact .conjIntro (.conjLeft (.conjRight pt))
      ((Proof.conjLeft rel).symmEq.eqTrans (.conjRight old))
  · let P := Formula.eq (hd g) (.numeral 4)
    have tag := (PRA.under P head).eqTrans assumeEq
    have old := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight (Proof.conjRight prior)))) tag
    have pt := single (m := 4) (by decide) (by decide) (PRA.under P cmp) tag
    exact .conjIntro (.conjLeft (.conjRight pt))
      (moveTag (Color.agree (PRA.under P board) pt) (.conjRight old))
  · let P := Formula.eq (hd g) (.numeral 5)
    have tag := (PRA.under P head).eqTrans assumeEq
    have old := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight (Proof.conjRight prior)))) tag
    have pt := rowPoint (PRA.under P cmp) tag
    exact Subject.change (.refl _) (PRA.under P e) (PRA.under P (tailEqOf (tailEqOf num)))
      (Subject.replace (.conjLeft (.conjRight pt)) (reverse (Color.agree (PRA.under P board) pt)) old)

end Facts

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
