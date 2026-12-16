import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumMachine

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

def single (x : Term n) := push x .zero

def singleStore (store : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (h : Proof Δ (checked labels N p s log w f x c)) :
    let z := pointer c
    Proof Δ (Store.state N p s log stack trees w (single f) (single x) (single (noteAt z))
      (single (refAt z)) (single z) (single c)) := by
  have clear : Proof Δ (Store.state N p s log stack trees w .zero .zero .zero .zero .zero .zero) :=
    .conjIntro (.conjIntro (.conjLeft (.conjLeft store)) (Track.Batch.empty _ _ _ _ _ _))
      (.conjIntro (.conjLeft (.conjRight store)) (.conjIntro (Context.empty _ _ _ _ _) Context.linkedEmpty))
  exact Store.enter clear (Context.useExact (.conjLeft h))

def singleChecks (joint : Proof Δ (Ledger.checks labels N p s log stack trees ctx xs cs))
    (h : Proof Δ (checked labels N p s log w f x c)) :
    Proof Δ (Ledger.checks labels N p s log stack trees (single f) (single x) (single c)) := by
  have ledger := Joint.book joint
  have ok := Proof.conjRight h
  exact .conjIntro (.conjIntro (.conjLeft (Joint.guard joint)) (Inspect.add (Inspect.empty _) (.conjLeft ok)))
    (.conjIntro (.conjIntro (.conjLeft (Joint.sound joint)) (Deep.add Deep.empty (.conjLeft (.conjRight ok))))
      (.conjIntro (State.sync ledger) (.conjIntro (State.boards ledger) (.conjIntro (State.saved ledger)
        (TreeCheck.add (TreeCheck.empty _ _) (.conjRight (.conjRight ok)))))))

def returnTrip {arg : Term n}
    (run : Synced Δ driver p i g s (control w xs))
    (safe : Proof Δ (Mixed.sites gate log))
    (rows : Proof Δ (Store.state ((source driver).budget p) p s log stack trees y
      (single (neg f)) (single d) ann refs ms cs))
    (plan : let N := (source driver).budget p
      Proof Δ (.eq (.ternary emit N p (Anchor.packed g s (control w xs)))
        (.ternary afterCode N (pair (tableAt p) (.unary .succ s)) (pair .zero (pair d arg))))) :
    let t := pick (single (neg f)) ann (neg f)
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t) (Mixed.nextFor t arg) := by
  have path := Store.route safe rows (memHead _ _)
  have change := (Exit.getEq (Exit.newest (Δ := Δ) .zero .zero (neg f) d)).symmEq.eqTrans
    (Exit.getEq path.sel)
  have emit := plan.eqTrans (mapThree afterCode (.refl _) (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode change (.refl _))))
  have empty := Multi.empty (Proof.conjLeft (Proof.conjRight run.state))
  exact Cert.Vault.Special.resume path.jump (Multi.finish run empty (Denials.useLive path.ret) emit)

end Minimum.Reply

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
