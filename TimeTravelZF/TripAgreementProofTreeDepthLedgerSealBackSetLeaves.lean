import TimeTravelZF.TripAgreementWidthPayload
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackEdges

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

namespace Ordinary
open Separate
variable (clr : Proof Δ (Clear.archive log))
  (old : Running Δ driver replayGate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
  (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
  (resume : ∀ {F G : Formula n}, Full.Next (G :: F :: Δ) driver replayGate p i R)
  (special : ∀ {F G : Formula n}, Full.Handler (G :: F :: Δ) driver replayGate p i R)
include clr old check width resume special

def applyInsert :
    Proof Δ (.imp (enabled (Leaf.rule 18 Leaf.insertKeys) Replace.scanner x ctx) R) := by
  let F := enabled (Leaf.rule 18 Leaf.insertKeys) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let t := Term.unary .rightCode z
  let b := Term.unary .leftCode t
  let c := Term.unary .rightCode t
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have l : Proof (F :: Δ) (.eq (.app .leftCode ys) a) := .refl _
  have r : Proof (F :: Δ) (.eq (.app .rightCode ys) t) := .refl _
  have u := unaryComp .leftCode _ ys r
  have arg := (PairRange.allPairs (Δ := F :: Δ) z).symmEq.eqTrans
    (mapTwo .pairCode (.refl a) (PairRange.allPairs t).symmEq)
  have info := Leaf.elim en
  have keys := Proof.conjRight info
  have roof := memberBridge (memTransport (.refl _) (fixedEq 3 u).symmEq (.conjLeft keys))
  have order := memberBridge (memTransport (.refl _) (Leaf.tag 2 l u).symmEq (.conjLeft (.conjRight keys)))
  have key : Proof (F :: Δ) (.eq (.app TriggerKeys.insertKey ys)
      (.unary TriggerKeys.insertKey (pair a (pair b c)))) := mapOne TriggerKeys.insertKey arg
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 key).symmEq
    (.conjLeft (.conjRight (.conjRight keys))))
  have shape := (Proof.conjLeft info).eqTrans (leafChange arg)
  have sc := WidthScan.insertPart (WidthScan.change shape (.refl _) (PRA.under F width))
  exact .impIntro (Full.dispatchInsert (PRA.under F clr) ((old.weaken F).change shape)
    (PRA.under F check) sc roof order hit resume special)

def applyCollection :
    Proof Δ (.imp (enabled Replace.rule Replace.scanner x ctx) R) := by
  let F := enabled Replace.rule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  let z := argument x
  let a := Term.unary .leftCode z
  let c := Term.unary .rightCode z
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have arg := (PairRange.allPairs (Δ := F :: Δ) z).symmEq
  have info := Leaf.elim (j := 19) (keys := [fixed 8 TriggerKeys.collectKey]) en
  have key : Proof (F :: Δ) (.eq (.app TriggerKeys.collectKey ys)
      (.unary TriggerKeys.collectKey (pair a c))) := mapOne TriggerKeys.collectKey arg
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 key).symmEq (.conjLeft (.conjRight info)))
  have shape := (Proof.conjLeft info).eqTrans (leafChange arg)
  have sc := WidthScan.collectPart (WidthScan.change shape (.refl _) (PRA.under F width))
  exact .impIntro (Full.dispatchCollect (PRA.under F clr) ((old.weaken F).change shape)
    (PRA.under F check) (.conjLeft sc) (.conjRight sc) hit resume special)

end Ordinary

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
