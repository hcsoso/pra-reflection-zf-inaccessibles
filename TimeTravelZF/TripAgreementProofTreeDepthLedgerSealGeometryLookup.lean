import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryRules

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

namespace Seal.Geometry

def change (l : Proof Δ (.eq i a)) (r : Proof Δ (.eq j b)) (eq : Proof Δ (.eq x y))
    (h : Proof Δ (needed labels s i j x)) : Proof Δ (needed labels s a b y) := by
  have rel := reflex s r
  have chain := mapTwo .nodeCode (Proof.refl (.numeral 1)) (tailEqOf (tailEqOf eq))
  exact Member.map (.conjLeft rel) (mapTwo getDefault (.refl _) (.conjRight rel)) h
    (fun p => TraceOrder.reindex (PRA.under _ (PRA.under _ chain)) (PRA.under _ (PRA.under _ l)) p)

def reframe (e : Proof Δ (Context.equalEnv w y)) (h : Proof Δ (entry labels s y f x)) :
    Proof Δ (entry labels s w f x) := by
  have obj := (Proof.conjLeft e).symmEq
  have l := mapTwo getDefault obj (Proof.refl (lhs f))
  have r := mapTwo getDefault obj (Proof.refl (rhs f))
  have t := mapTwo getDefault obj (Proof.refl (tl f))
  exact .conjIntro (.impIntro (change (PRA.under _ l) (PRA.under _ r) (.refl _)
    (.impElim (PRA.under _ (.conjLeft h)) assumeEq)))
    (.conjIntro (.impIntro (TriggerDraw.shiftEdge (.refl _) (PRA.under _ t)
      (.impElim (PRA.under _ (.conjLeft (.conjRight h))) assumeEq)))
      (.impIntro (TraceOrder.reindex (.refl _) (PRA.under _ r)
        (.impElim (PRA.under _ (.conjRight (.conjRight h))) assumeEq))))

def rule (labels s : Term n) : ReframeCheck.Rule (paramCourse step) s (pair labels s) where
  read old h := .conjRight (read old h)
  write := by
    intro Γ N p log y f x c w old h kids
    exact (mapTwo (paramCourse step) (Reframe.runEq w old) (.refl (pair labels s))).eqTrans
      (make _ _ (.conjIntro (reframe (Reframe.agreesWith w y) (.conjLeft (read old h))) kids))

def rebind (old : Proof Δ (valid N p s log y f x c)) (h : Proof Δ (ok labels s c)) :
    Proof Δ (ok labels s (Reframe.run w c)) := by
  refine ReframeCheck.preserve (envArg := pair labels s) (op := paramCourse step) ?_ old h
  simp only [pair,rise,Term.rename_binary]
  exact rule _ _

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (aligned labels s ctx xs cs))
include old guard

def lookup (hit : Proof Δ (mem ctx f)) :
    Proof Δ (entry labels s w f (Exit.get ctx xs f)) := by
  have data := Store.lookup old hit
  exact reframe (.conjRight data) (.conjLeft (read (.conjLeft data) (select guard hit)))

def lookupBank (hit : Proof Δ (mem ctx (tagTerm 4 a))) :
    Proof Δ (boundedEdge s (Bank.top (Bank.tokenAt ctx xs a)) (Facts.pt w a)) :=
  TriggerDraw.shiftEdge (.refl _) (mapTwo getDefault (.refl _) (tailEq _ _))
    (.impElim (.conjLeft (.conjRight (lookup old guard hit))) (headEq _ _))

def lookupRow (hit : Proof Δ (mem ctx (joinCode 5 b a))) :
    Proof Δ (TraceOrder.valid s (Facts.pt w a) (Exit.get ctx xs (joinCode 5 b a))) :=
  TraceOrder.reindex (.refl _) (mapTwo getDefault (.refl _) (rightField 5 _ _))
    (.impElim (.conjRight (.conjRight (lookup old guard hit))) (headEq _ _))

def lookupMember (hit : Proof Δ (mem ctx (joinCode 1 a b))) :
    Proof Δ (needed labels s (Facts.pt w a) (Facts.pt w b) (Exit.get ctx xs (joinCode 1 a b))) :=
  change (mapTwo getDefault (.refl _) (leftField 1 _ _))
    (mapTwo getDefault (.refl _) (rightField 1 _ _)) (.refl _)
    (.impElim (.conjLeft (lookup old guard hit)) (headEq _ _))

end Seal.Geometry
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
