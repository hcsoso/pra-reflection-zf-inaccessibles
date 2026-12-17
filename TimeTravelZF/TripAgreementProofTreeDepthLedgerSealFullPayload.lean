import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullLogical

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
namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def finish (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (arg : Proof Δ (Context.usable N p s log w f x c))
    (seen : Proof Δ (TreeCheck.ok labels s c)) (safe : Proof Δ (Inspect.ok s c))
    (geo : Proof Δ (Geometry.ok labels s c))
    (ret : let t := pick ctx ann (neg f)
           let r := pick ctx refs (neg f)
           let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
           Proof Δ (LeftPlan.completeAt labels tape N p s log stack trees t r x out)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    Proof Δ (completeAt labels tape N p s log stack trees t r x out) := by
  have J := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  exact .conjIntro ret (.conjIntro (liveAt data denied) (.conjIntro (returnTape ok) (Geometry.State.invoke (.conjRight (.conjRight ok)) (Joint.book J) data
    (.conjLeft (Joint.guard J)) denied arg seen safe geo)))

def rowLeaf (h : Proof Δ (TraceOrder.valid s (Facts.pt w a) x)) :
    Proof Δ (Geometry.ok labels s (atom w (joinCode 5 b a) x)) :=
  Geometry.leaf (by decide) (.conjIntro (inactive (i := 5) (j := 1) (by decide)) (.conjIntro (inactive (i := 5) (j := 4) (by decide))
    (.impIntro (PRA.under _ (TraceOrder.reindex (.refl _)
      (mapTwo getDefault (.refl _) (rightField 5 b a).symmEq) h)))))

def payloadRow (h : Proof Δ (TraceOrder.valid s (Facts.pt w b) (Row.chain x))) :
    Proof Δ (Geometry.ok labels s (atom (Env.extended true w (Row.level x)) (Row.atZero b) (Row.chain x))) :=
  rowLeaf (TraceOrder.reindex (.refl _)
    (Env.readMap (Proof.conjLeft (Env.extendEq true w (Row.level x))) b).symmEq h)

def supplyTree (w j i b x y arg : Term n)
    (path : Proof Δ (TraceOrder.valid s j y))
    (trace : Proof Δ (TraceOrder.valid s j (Row.chain x))) :
    let v := Env.extended false w j
    let f := joinCode 1 .zero (plus i .one)
    let g := joinCode 5 b .zero
    let c := node (header (Row.supply i b) arg w .zero)
      (pairProof v f g x y (atom v f x) (atom v g y)) .zero
    Proof Δ (Geometry.ok labels s c) := by
  have eq := Proof.conjLeft (Env.extendEq (Δ := Δ) false w j)
  have pt := (Env.readMap eq .zero).eqTrans (Env.first _ _)
  have pt' := (Env.readMap eq (lhs (joinCode 1 .zero (plus i .one)))).eqTrans
    ((mapTwo getDefault (.refl _) (leftField 1 _ _)).eqTrans (Env.first _ _))
  have h := TraceOrder.reindex (.refl _) pt'.symmEq trace
  refine Geometry.object (Geometry.combine (Geometry.leaf (by decide) ?_)
    (rowLeaf (TraceOrder.reindex (.refl _) pt.symmEq path)))
  exact .conjIntro (.impIntro (.impIntro (.conjIntro
    (.impIntro (PRA.under _ (PRA.under _ (PRA.under _ h))))
    (.impIntro (PRA.under _ (PRA.under _ (PRA.under _ h)))))))
    (.conjIntro (inactive (by decide)) (inactive (by decide)))

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
