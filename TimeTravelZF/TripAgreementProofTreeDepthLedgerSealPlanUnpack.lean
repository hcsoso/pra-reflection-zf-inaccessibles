import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanApply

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
namespace Seal.LeftPlan
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def add (old : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (safe : Proof Δ (Inspect.ok s c)) (arith : Proof Δ (Deep.ok c))
    (seen : Proof Δ (TreeCheck.ok labels s c)) (phys : Proof Δ (Physical.ok s c))
    (sealedOk : Proof Δ (Tree.ok labels tape (size tape) s c)) :
    Proof Δ (active labels tape N p s log stack trees (push f ctx) (push x xs) (push c cs)) := by
  have base := Proof.conjLeft old
  have J := Proof.conjLeft base
  have G := Joint.guard J
  have D := Joint.sound J
  have B := Proof.conjRight base
  have extra := Proof.conjRight old
  exact .conjIntro (.conjIntro
    (.conjIntro (.conjIntro (.conjLeft G) (Inspect.add (.conjRight G) safe))
      (.conjIntro (.conjIntro (.conjLeft D) (Deep.add (.conjRight D) arith))
        (Ledger.State.add (Joint.book J) seen)))
    (.conjIntro (Physical.State.extend (.conjLeft B) phys) (.conjRight B)))
    (.conjIntro (Seal.State.add (.conjLeft extra) sealedOk) (.conjRight extra))

def unpack (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (A B : F) (u : Aux.Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.unpack A B u,o,m,Γ⟩)
    (ok : (Aux.Tree.unpack A B u).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (step : Next Δ driver gate p i R) : Proof Δ R := by
  have st := Running.quotedUnpack A B u lt h ok addr bound old
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have key := Encode.join (Encode.ident (Δ := Δ) (form A)) (Encode.ident (form B))
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 9 key))
  have tree := Store.lookup old.data hit
  have kids := Proof.conjRight (ProofTree.split (Proof.conjLeft tree))
  have env := Proof.conjRight tree
  have rows := Context.add (Context.add (Store.current old.data)
    (Context.changeEnv env (Context.useExact (.conjRight kids))))
    (Context.changeEnv env (Context.useExact (.conjLeft kids)))
  have base := Proof.conjLeft check
  have J := Proof.conjLeft base
  have I := Inspect.split (Proof.conjLeft tree) (Inspect.select (.conjRight (Joint.guard J)) hit)
  have D := Deep.split (Proof.conjLeft tree) (Deep.select (.conjRight (Joint.sound J)) hit)
  have L := TreeCheck.split (Proof.conjLeft tree)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
  have P := Physical.split (Proof.conjLeft tree)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
  have S := Tree.split (Proof.conjLeft tree)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight check))) hit)
  exact step st (draw (Anchor.index s g) .zero
    (add (add check (.conjRight I) (.conjRight D) (.conjRight L) (.conjRight P) (.conjRight S))
      (.conjLeft I) (.conjLeft D) (.conjLeft L) (.conjLeft P) (.conjLeft S)) rows)

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
