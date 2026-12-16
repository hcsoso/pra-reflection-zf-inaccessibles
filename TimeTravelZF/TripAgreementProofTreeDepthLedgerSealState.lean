import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealSavedWrite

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

namespace Seal
open Support (clock)
variable {tape more : Term n}

def state (labels tape s log trees ctx xs cs : Term n) :=
  Formula.conj (.eq (size tape) (clock s))
    (.conj (ArchiveCheck.valid labels tape (size tape) s log trees)
      (Tree.aligned labels tape (size tape) s ctx xs cs))

def start (N : Term n) :
    Proof Δ (state seedLabels seedLabels (Anchor.initial N) .zero .zero .zero .zero .zero) :=
  .conjIntro (Ledger.State.sync (Ledger.start N))
    (.conjIntro (.conjIntro (.refl _) (Entries.nil _ _)) (Tree.empty _ _ _ _))

def later (N s x k : Term n) (sync : Proof Δ (.eq (size tape) (clock s)))
    (len : Proof Δ (.eq (size more) (clock (output N s x k)))) :
    Proof Δ (Internal.lower (size more) (size tape)) := by
  have h := len.eqTrans (Support.Check.Origin.timeDraw _ _ _ _)
  exact extendBound (fitOfGap h.symmEq) (fitOfGap (mapTwo .add sync (.refl _)))

namespace State
variable (h₀ : Proof Δ (state labels tape s log trees ctx xs cs))
include h₀

def sync : Proof Δ (.eq (size tape) (clock s)) := .conjLeft h₀
def saved : Proof Δ (ArchiveCheck.valid labels tape (size tape) s log trees) := .conjLeft (.conjRight h₀)
def active : Proof Δ (Tree.aligned labels tape (size tape) s ctx xs cs) := .conjRight (.conjRight h₀)

def restrict (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (state labels tape s log trees g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  .conjIntro (sync h₀) (.conjIntro (saved h₀) (Tree.keep (active h₀) sub))

def add (h : Proof Δ (Tree.ok labels tape (size tape) s c)) :
    Proof Δ (state labels tape s log trees (push f ctx) (push x xs) (push c cs)) :=
  .conjIntro (sync h₀) (.conjIntro (saved h₀) (Tree.add (active h₀) h))

variable (book : Proof Δ (Ledger.state labels s log trees ctx xs cs))
    (guard : Proof Δ (Guard.valid N p s log stack trees))
include book guard

def advance (x k : Term n) (E : Extends (rise labels) (rise next)) (T : Extends (rise tape) (rise more))
    (len : Proof Δ (.eq (size more) (clock (output N s x k))))
    (old : Proof Δ (Context.checks N p s log w ctx xs cs)) :
    Proof Δ (state next more (output N s x k) log trees ctx xs cs) := by
  have lt := later _ _ _ _ (sync h₀) len
  have A := Ledger.State.sync book
  have B := Ledger.State.boards book
  refine .conjIntro len (.conjIntro
    (ArchiveCheck.draw _ _ E T lt A B guard (Ledger.State.saved book) (saved h₀))
    (Keep.rows ?_ E ?_ T lt old (Stay.current A B) (Ledger.State.active book) (active h₀)))
  · rw [Cert.riseOutput]
    exact Stay.draw _ _ _ _
  · rw [Cert.riseOutput]
    exact ⟨fun h => drawSame _ _ _ h⟩

def plain (x k : Term n) (old : Proof Δ (Context.checks N p s log w ctx xs cs)) :
    Proof Δ (state (Support.Check.Origin.next labels k) (Support.Check.Origin.next tape k)
      (output N s x k) log trees ctx xs cs) :=
  advance h₀ book guard _ _ (blankRise labels k) (blankRise tape k)
    (Support.Check.Origin.nextSize _ _ _ (sync h₀)) old

end State
end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
