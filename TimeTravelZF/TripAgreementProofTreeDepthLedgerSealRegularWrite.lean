import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularSave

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

open Minimum.Build (destinations)
open SetLog (withSets)

def registered (labels tape N p g s a y d m log stack trees w ctx xs ann refs ms cs b : Term n) :=
  let c := memberTree a y m
  let l := insertedLog N g s a y d m log b c
  Formula.conj (destinations (withSets Gate.code) l)
    (.conj (Clear.archive l)
      (Snapshot.holds N (offered N g s y) (Snapshot.endLabels labels s) (Snapshot.endLabels tape s)
        p l (snoc stack (packets b c)) (snoc trees (stash b c)) w ctx xs ann refs ms cs))

def write (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (cap : Proof Δ (Internal.lower N (.numeral 2)))
    (safe : Proof Δ (destinations (withSets Gate.code) log))
    (clr : Proof Δ (Clear.archive log))
    (old : Proof Δ (Snapshot.holds N (pinned N g s y) (pinLabels labels s) (pinLabels tape s)
      p log stack trees w ctx xs ann refs ms cs))
    (deny : Entry Δ (pinLabels labels s) (pinLabels tape s) N p (pinned N g s y) log (frame a y) (neg goal) d b)
    (member : Evidence Δ (pinLabels labels s) (pinLabels tape s) (pinned N g s y) y a m) :
    Proof Δ (registered labels tape N p g s a y d m log stack trees w ctx xs ann refs ms cs b) := by
  have base := Proof.conjLeft (Proof.conjRight old)
  have book := Joint.book (Proof.conjLeft (Proof.conjLeft base))
  have sync := Stay.current (Ledger.State.sync book) (Ledger.State.boards book)
  have len := Seal.State.sync (Proof.conjLeft (Proof.conjRight base))
  have data := dependencies deny (member.saved N p log)
  have rows := Rows.change (viewEq y ok pos) (data.save (pinHistory g s y) sync len)
  have last := Snapshot.advance (Anchor.index s g) .one old
  exact .conjIntro (sites a y d m _ _ safe ok pos cap)
    (.conjIntro (preserveClear _ _ _ _ _ _ _ _ _ clr)
      (.conjIntro (Write.store rows (.conjLeft last)) (Write.full rows (.conjRight last))))

def initialWrite (old : Running Δ driver (withSets Gate.code) p j g s (Funding.terminal 20 (pair i a) ctx)
    ctx pc w xs log stack trees ann refs ms cs)
    (active : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (clear : Proof Δ (Clear.state s log))
    (hit : Proof Δ (mem ctx (joinCode 1 i a)))
    (deny : let N := (source driver).budget p
            let y := Facts.pt w i
            Entry Δ (pinLabels labels s) (pinLabels tape s) N p (pinned N g s y) log
              (frame (Facts.pt w a) y) (neg goal) (Exit.get ctx xs (neg (target a))) b) :
    Proof Δ (registered labels tape ((source driver).budget p) p g s (Facts.pt w a) (Facts.pt w i)
      (Exit.get ctx xs (neg (target a))) (Exit.get ctx xs (joinCode 1 i a))
      log stack trees w ctx xs ann refs ms cs b) := by
  have ok := Proof.conjLeft (Proof.conjRight old.run.site.sync.state)
  have pos := positiveOf (withinPrev (Funding.enough old.run.funds.localBound))
  have pinState := pinBlock (Facts.pt w i) ok pos (.conjIntro old.data active)
  exact write ok pos (withinPrev (large _ _)) (.conjIntro old.sites old.past) (.conjRight clear)
    pinState deny (Evidence.selected pinState hit)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
