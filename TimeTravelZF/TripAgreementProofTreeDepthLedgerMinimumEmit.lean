import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumPlan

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

namespace Minimum.Build

def routeMinimum {ys : Fin 3 → Term n} (h : Multi.Route Δ ys 26) :
    Proof Δ (.eq (.app Numeric.execute ys) (.app (prepared MinPlan.plan) ys)) := by
  have e : Proof Δ (.eq (.app Reindex.extra ys) (.app (prepared MinPlan.plan) ys)) := by
    refine h.miss 17 (by decide) (h.miss 21 (by decide) (h.miss 23 (by decide) ?_))
    refine takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head) ?_
    refine takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head) ?_
    exact h.miss 20 (by decide) (h.hit (.refl _))
  exact takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head)
    (skipLt 10 16 _ h.op (skipLt 17 9 _ h.op (skipLt 22 4 _ h.op
      (skipLt 23 3 _ h.op (skipLt 24 2 _ h.op (skipLt 26 0 _ h.op (takeLt 26 _ h.op e)))))))

def emitMinimum (A : F) (t : Num) (g a pc : Term n)
    (budget : Proof Δ (funds A N s w))
    (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (checks : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg (goal A))))
    (hit : Proof Δ (mem ctx (val (form (A.instN t))))) :
    let k := Truth.value w t
    let x := Anchor.index s g
    let b := mid N s x (lengthTwo k)
    let d := pick ctx xs (neg (goal A))
    let y := pick ctx xs (val (form (A.instN t)))
    let arg := argument k y (recordAt d (count b) w k)
    Proof Δ (.conj (.eq (.ternary emit N p (Anchor.packed g s
        (Multi.leaf 26 (operands A t a) ctx pc w xs)))
      (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
        (pair (Birth.tape x (lengthTwo k)) (pair d arg))))
      (initialReturn A t labels N p s x log stack trees w ctx xs ann refs cs)) := by
  have rows := Store.current store
  have sel := planEq A t N s g a w (Proof.conjLeft (Inputs.select rows hit))
    (Proof.conjLeft (Inputs.select rows denied))
  have called := invokeFirst A t (Anchor.index s g) budget store checks denied hit
  have prep := sel.eqTrans (mapTwo .pairCode (Proof.refl _) (Proof.conjLeft called))
  have h := Multi.route (Δ := Δ) N (tableAt p) g s .zero 26 (operands A t a) ctx .zero .zero pc w xs
  exact .conjIntro (Multi.planned N p g s .zero 26 (operands A t a) ctx .zero .zero pc w xs
    (prep := MinPlan.plan) (routeMinimum h) prep) called

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
