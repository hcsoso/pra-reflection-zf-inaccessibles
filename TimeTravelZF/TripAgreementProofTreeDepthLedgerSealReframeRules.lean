import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealReframe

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
namespace Seal.ReframeCheck
variable {tape bound : Term n}

def physicalRule (s : Term n) : Rule (paramCourse Physical.step) s s where
  read old h := .conjRight (Physical.read old h)
  write := by
    intro Γ N p log y f x c w old h kids
    exact (mapTwo (paramCourse Physical.step) (Reframe.runEq w old) (.refl s)).eqTrans
      (Physical.make _ _ (.conjIntro
        (Physical.rebind (Reframe.agreesWith w y) (.conjLeft (Physical.read old h))) kids))

def sealRule (labels tape bound s : Term n) :
    Rule (paramCourse Tree.step) s (pair (pair labels tape) (pair bound s)) where
  read old h := .conjRight (Tree.read old h)
  write := by
    intro Γ N p log y f x c w old h kids
    exact (mapTwo (paramCourse Tree.step) (Reframe.runEq w old)
      (.refl (pair (pair labels tape) (pair bound s)))).eqTrans
      (Tree.make _ _ (.conjIntro
        (Seal.reframe (Reframe.agreesWith w y) (.conjLeft (Tree.read old h))) kids))

def physical (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (Physical.ok s c)) :
    Proof Δ (Physical.ok s (Reframe.run w c)) :=
  preserve (physicalRule _) old ok

def seals (old : Proof Δ (valid N p s log y f x c)) (ok : Proof Δ (Tree.ok labels tape bound s c)) :
    Proof Δ (Tree.ok labels tape bound s (Reframe.run w c)) := by
  refine preserve (envArg := pair (pair labels tape) (pair bound s)) (op := paramCourse Tree.step)
    ?_ old ok
  simp only [pair,rise,Term.rename_binary]
  exact sealRule _ _ _ _

end Seal.ReframeCheck
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
