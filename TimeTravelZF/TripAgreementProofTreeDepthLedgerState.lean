import TimeTravelZF.TripAgreementProofTreeDepthLedgerSavedWrite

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

open Support (clock)
open Context (usable)
open Cert (sent)

def state (labels s log trees ctx xs cs : Term n) :=
  Formula.conj (.eq (size labels) (clock s))
    (.conj (Color.Checked.state s)
      (.conj (Saved.valid labels s log trees) (TreeCheck.aligned labels s ctx xs cs)))

def seedLabels : Term n := push .zero (push .zero .zero)

def start (N : Term n) :
    Proof Δ (state seedLabels (Anchor.initial N) .zero .zero .zero .zero .zero) := by
  have len : Proof Δ (.eq (size (seedLabels (n := n))) (.numeral 2)) :=
    (sizeCons _ _).eqTrans (mapOne .succ ((sizeCons _ _).eqTrans (mapOne .succ sizeNil)))
  have eq := (mapOne Lists.size (Color.Boards.pagesEq (Δ := Δ) N)).eqTrans
    ((sizeCons _ _).eqTrans (mapOne .succ ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))))
  exact .conjIntro (len.eqTrans eq.symmEq) (.conjIntro (Color.Checked.start _)
    (.conjIntro (.conjIntro (.refl _) (Entries.nil _ _)) (TreeCheck.empty _ _)))

def blankRise (labels k : Term n) :
    Extends (rise labels) (rise (Support.Check.Origin.next labels k)) := by
  have e : rise (Support.Check.Origin.next labels k) =
      Support.Check.Origin.next (rise labels) (rise k) := by
    simp only [Support.Check.Origin.next,Support.Check.Origin.pad,rise,Term.rename_binary]
  intro Γ i x h
  rw [e]
  exact blankDraw _ _ h

namespace State
variable (h₀ : Proof Δ (state labels s log trees ctx xs cs))
include h₀

def sync : Proof Δ (.eq (size labels) (clock s)) := .conjLeft h₀
def boards : Proof Δ (Color.Checked.state s) := .conjLeft (.conjRight h₀)
def saved : Proof Δ (Saved.valid labels s log trees) := .conjLeft (.conjRight (.conjRight h₀))
def active : Proof Δ (TreeCheck.aligned labels s ctx xs cs) := .conjRight (.conjRight (.conjRight h₀))

def restrict (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (state labels s log trees g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  .conjIntro (sync h₀) (.conjIntro (boards h₀)
    (.conjIntro (saved h₀) (TreeCheck.keep (active h₀) sub)))

def add (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (state labels s log trees (push f ctx) (push x xs) (push c cs)) :=
  .conjIntro (sync h₀) (.conjIntro (boards h₀)
    (.conjIntro (saved h₀) (TreeCheck.add (active h₀) h)))

def advance (x k : Term n) (E : Extends (rise labels) (rise next))
    (len : Proof Δ (.eq (size next) (clock (output N s x k))))
    (guard : Proof Δ (Guard.valid N p s log stack trees))
    (old : Proof Δ (Context.checks N p s log w ctx xs cs)) :
    Proof Δ (state next (output N s x k) log trees ctx xs cs) :=
  .conjIntro len (.conjIntro (Color.Checked.draw _ _ _ (boards h₀))
    (.conjIntro (Saved.draw _ _ E (sync h₀) (boards h₀) guard (saved h₀))
      (Stay.drawRows _ _ E old (Stay.current (sync h₀) (boards h₀)) (active h₀))))

def plain (x k : Term n) (guard : Proof Δ (Guard.valid N p s log stack trees))
    (old : Proof Δ (Context.checks N p s log w ctx xs cs)) :
    Proof Δ (state (Support.Check.Origin.next labels k) (output N s x k) log trees ctx xs cs) :=
  advance h₀ _ _ (blankRise labels k)
    (Support.Check.Origin.nextSize _ _ _ (sync h₀)) guard old
end State

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
