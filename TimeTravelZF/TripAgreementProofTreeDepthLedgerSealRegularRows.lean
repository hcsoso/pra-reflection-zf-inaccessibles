import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularSites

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

namespace Seal.Regular
open TriggerDraw

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

structure Entry (Δ : List (Formula n)) (labels tape N p s log w f x c : Term n) where
  proof : Proof Δ (TriggerDraw.verified labels N p s log w f x c)
  record : Proof Δ (Tree.ok labels tape (size tape) s c)
  geometry : Proof Δ (Geometry.ok labels s c)

structure Rows (Δ : List (Formula n)) (labels tape N p s log w ctx xs ann refs ms cs : Term n) where
  packets : Proof Δ (Track.Batch.allRows N p s log w (Env.obj w) ctx xs ann refs ms)
  context : Proof Δ (Context.checks N p s log w ctx xs cs)
  linked : Proof Δ (Context.linked ctx cs ms)
  safety : Proof Δ (Inspect.aligned s ctx xs cs)
  arithmetic : Proof Δ (Deep.aligned ctx xs cs)
  ledger : Proof Δ (TreeCheck.aligned labels s ctx xs cs)
  physical : Proof Δ (Physical.aligned s ctx xs cs)
  records : Proof Δ (Tree.aligned labels tape (size tape) s ctx xs cs)
  geometry : Proof Δ (Geometry.aligned labels s ctx xs cs)

def Rows.empty (labels tape N p s log w : Term n) :
    Rows Δ labels tape N p s log w .zero .zero .zero .zero .zero .zero :=
  ⟨Track.Batch.empty _ _ _ _ _ _,Context.empty _ _ _ _ _,Context.linkedEmpty,Inspect.empty _,
    Deep.empty,TreeCheck.empty _ _,Physical.empty _,Tree.empty _ _ _ _,Geometry.empty _ _⟩

def Rows.cons (old : Rows Δ labels tape N p s log w ctx xs ann refs ms cs)
    (head : Entry Δ labels tape N p s log w f x c) :
    let z := pointer c
    Rows Δ labels tape N p s log w (push f ctx) (push x xs) (push (noteAt z) ann)
      (push (refAt z) refs) (push z ms) (push c cs) := by
  have check := Proof.conjLeft head.proof
  have tree := Proof.conjLeft check
  have rest := Proof.conjRight check
  have data := old.packets
  exact ⟨.conjIntro (Inputs.extend (.conjLeft data) (ProofTree.active tree))
    (.conjIntro (Inputs.extend (.conjLeft (.conjRight data)) (Track.Batch.mirrorIn false f (.refl _)))
      (Inputs.extend (.conjRight (.conjRight data)) (Track.Batch.mirrorIn true f (.refl _)))),
    Context.add old.context (Context.useExact tree),Context.linkedAdd old.linked (.refl _) f,
    Inspect.add old.safety (.conjLeft rest),Deep.add old.arithmetic (.conjLeft (.conjRight rest)),
    TreeCheck.add old.ledger (.conjRight (.conjRight rest)),Physical.add old.physical (.conjRight head.proof),
    Tree.add old.records head.record,Geometry.add old.geometry head.geometry⟩

def annotations (b c : Term n) := stash (noteAt (pointer b)) (noteAt (pointer c))
def references (b c : Term n) := stash (refAt (pointer b)) (refAt (pointer c))
def packets (b c : Term n) := stash (pointer b) (pointer c)
def memberFormula : Term n := val (form (.mem 1 0))

def dependencies (deny : Entry Δ labels tape N p s log (frame a y) (neg goal) d b)
    (member : Entry Δ labels tape N p s log (frame a y) memberFormula m c) :
    Rows Δ labels tape N p s log (frame a y) depsCtx (stash d m)
      (annotations b c) (references b c) (packets b c) (stash b c) :=
  ((Rows.empty _ _ _ _ _ _ _).cons member).cons deny

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
