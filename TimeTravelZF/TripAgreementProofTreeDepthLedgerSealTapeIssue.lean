import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTapeMove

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

namespace Seal.TapeGeometry
open Path.Copy (L)
variable {tape more bound e : Term n}

open Color.Boards (castEntries single)

def emptyRow (labels s : Term n) :
    Proof Δ (Entries.valid inspect (pair labels s) .zero) :=
  encode (.impIntro (.absurd (.impElim (branchAssumption _) (.refl _))))

def initial (N : Term n) : Proof Δ (valid seedLabels seedLabels (Anchor.initial N)) := by
  have eq := (snocCons (Δ := Δ) .zero .zero .zero).eqTrans
    (mapTwo .nodeCode (.refl _) (snocNil _))
  exact castEntries eq.symmEq (Entries.append (single (emptyRow _ _)) (emptyRow _ _))

def advance (k : Term n) (E : Extends (rise labels) (rise next))
    (sync : Proof Δ (.eq (size labels) (Support.clock s))) (board : Proof Δ (Color.Checked.state s))
    (old : Proof Δ (Records.valid labels tape N p s log))
    (geo : Proof Δ (valid labels tape s)) :
    Proof Δ (valid next (Support.Check.Origin.next tape k) t) :=
  Records.padAll _ (emptyRow _ _) (Records.padAll _ (emptyRow _ _) (evolve E sync board old geo))

def store (h : Proof Δ (Geometry.ok labels (view s u) c)) :
    Proof Δ (row labels s (record k (payload i j x) (Records.body u w f c))) := by
  have eq := tailEq (Δ := Δ) (.numeral 1) (pair k (pair (payload i j x) (Records.body u w f c)))
  have block := Annotation.tail (Annotation.tail eq)
  exact .impIntro (PRA.under _ (change (Annotation.head block)
    (Annotation.tail (Annotation.tail (Annotation.tail block))) h))

def issue (g i j : Term n)
    (book : Proof Δ (Ledger.state labels s log trees ctx xs cs))
    (old : Proof Δ (Records.valid labels tape N p s log))
    (geo : Proof Δ (valid labels tape s))
    (arg : Proof Δ (TriggerDraw.verified labels N p s log w f x c))
    (checked : Proof Δ (Tree.ok labels tape (size tape) s c))
    (drawn : Proof Δ (Geometry.ok labels s c)) :
    Proof Δ (valid (Support.Check.Origin.next labels (.numeral 2))
      (Records.newTape tape N s g i j w f x c) (Exit.dst N s g)) := by
  have A := Ledger.State.sync book
  have B := Ledger.State.boards book
  have earlier := evolve (t := Exit.dst N s g) (blankRise labels (.numeral 2)) A B old geo
  refine Entries.append (Records.padAll .one (emptyRow _ _)
    (Records.padAll (.numeral 2) (emptyRow _ _) earlier)) (encode (store ?_))
  refine carry ?_ (blankRise _ _) ?_ (Stay.current A B) (Body.store arg checked) drawn
  · rw [Cert.riseView,Cert.risePage]
    exact Stay.save _ _ _ _
  · rw [Cert.riseView,Cert.risePage]
    exact Geometry.Moves.save _ _ _ _

end Seal.TapeGeometry
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
