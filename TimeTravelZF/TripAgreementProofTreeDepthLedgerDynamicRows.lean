import TimeTravelZF.TripAgreementProofTreeDepthLedgerSavedScope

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

namespace DynamicRows
open Cert.Retype (atPosition original)
variable {op : Program 2} {arg : Term n}

/-- A witness lifts all formulas but retains the physical positions of the
evidence. Rebuild by position, so equal formulas can keep distinct packets. -/
def cells (op : Program 2) (arg ctx : Term n) :=
  Travel.mapped op (indices (size ctx)) arg

def length (op : Program 2) (arg ctx : Term n) :
    Proof Δ (.eq (size (cells op arg ctx)) (size (imageOf Commute.targetLift ctx))) :=
  (Proof.conjRight ((sizeLaw op).prove (sizeRules _) (indices (size ctx)) .zero arg)).eqTrans
    ((rangeSize _).eqTrans (Cert.Retype.length _ _).symmEq)

def read (op : Program 2) (arg : Term n) (live : Proof Δ (inRange ctx i)) :
    Proof Δ (.eq (Env.get (cells op arg ctx) i) (.binary op i arg)) :=
  Inputs.value (mappedSlot op arg (rangeSlot live))

def transport {q r : Program 2}
    (base : Proof Δ (Context.checks N p s log y ctx xs cs))
    (source : Proof Δ (Inputs.aligned q u ctx xs cs))
    (step : ∀ {P : Formula n} {j : Term n}, Proof (P :: Δ) (inRange ctx j) →
      Proof (P :: Δ) (Context.usable N p s log y (Env.get ctx j) (Env.get xs j) (Env.get cs j)) →
      Proof (P :: Δ) (Inputs.atIndex q u ctx xs cs j) →
      Proof (P :: Δ) (Inputs.row r v (.unary Commute.targetLift (Env.get ctx j))
        (Env.get xs j) (.binary op j arg))) :
    Proof Δ (Inputs.aligned r v (imageOf Commute.targetLift ctx) xs (cells op arg ctx)) := by
  refine Inputs.build ((Proof.conjLeft source).eqTrans (Cert.Retype.length _ _).symmEq)
    (length _ _ _) (.impIntro ?_)
  let h := imageOf Commute.targetLift ctx
  let j := Inputs.witness (Inputs.inspect r) (size h) (Inputs.bundle v h xs (cells op arg ctx))
  let P := inRange h j
  have live := original (ctx := ctx) (i := j) (Δ := P :: Δ) assumeEq
  exact Inputs.change (atPosition _ live).symmEq (.refl _) (read op arg live).symmEq
    (step live (Context.take (Inputs.atRow (PRA.under P base) live))
      (Inputs.atRow (PRA.under P source) live))

def packets (base : Proof Δ (Context.checks N p s log y ctx xs cs))
    (link : Proof Δ (Context.linked ctx cs ms))
    (keep : ∀ {P : Formula n} {j : Term n}, Proof (P :: Δ) (inRange ctx j) →
      Proof (P :: Δ) (Context.usable N p s log y (Env.get ctx j) (Env.get xs j) (Env.get cs j)) →
      Proof (P :: Δ) (.eq (pointer (.binary op j arg)) (pointer (Env.get cs j)))) :
    Proof Δ (Context.linked (imageOf Commute.targetLift ctx) (cells op arg ctx) ms) := by
  refine Inputs.build (length _ _ _) ((Proof.conjLeft (Proof.conjRight link)).eqTrans
    (Cert.Retype.length _ _).symmEq) (.impIntro ?_)
  let h := imageOf Commute.targetLift ctx
  let j := Inputs.witness (Inputs.inspect Context.mirror) (size h)
    (Inputs.bundle .zero h (cells op arg ctx) ms)
  let P := inRange h j
  have live := original (ctx := ctx) (i := j) (Δ := P :: Δ) assumeEq
  have prior := Context.take (Inputs.atRow (PRA.under P base) live)
  have eq := (keep live prior).eqTrans (Context.mirrorRead (Inputs.atRow (PRA.under P link) live))
  exact Inputs.change (.refl _) (read op arg live).symmEq (.refl _) (Context.mirrorIn _ eq)

end DynamicRows
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
