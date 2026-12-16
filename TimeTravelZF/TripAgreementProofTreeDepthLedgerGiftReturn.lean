import TimeTravelZF.TripAgreementProofTreeDepthLedgerGifts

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

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (Guard.state N p s log stack trees ctx xs cs))
    (sound : Proof Δ (Deep.state log trees ctx xs cs))
    (book : Proof Δ (state labels s log trees ctx xs cs))
include old guard sound book

def common (g : Term n) (denied : Proof Δ (mem ctx (neg (Multi.commonTarget a b)))) :
    Proof Δ (together (Support.Check.Origin.next labels .one) N p (Reindex.board N g s)
      log stack trees ctx ann refs cs (Multi.commonTarget a b) (Multi.commonArg (count s))
      (roofProof w a b (count s))) := by
  have h := State.plain book (index s g) .one (Proof.conjLeft guard) (Store.current old)
  exact .conjIntro (Guard.common old guard g denied) (.conjIntro (Deep.common old sound g denied)
    (State.invoke h (Store.advance (index s g) .zero old) (Guard.draw _ _ (.conjLeft guard))
      denied (roofValid _ _ _ _ _ _ _ _) (roofTree _ _ _ _ _ _ _)))

def newBank (g : Term n) (denied : Proof Δ (mem ctx (neg Fresh.banks))) :
    Proof Δ (together (bankLabels labels) N p (Multi.bankBoard N s g) log stack trees ctx ann refs cs
      Fresh.banks (Multi.bankArg (count s)) (bankProof w (count s))) := by
  have h := State.plain book (index s g) (.numeral 3) (Proof.conjLeft guard) (Store.current old)
  have first := Store.advance (index s g) (.numeral 2) old
  have saved := Guard.draw (index s g) (.numeral 3) (Proof.conjLeft guard)
  have second := State.advance h (Multi.bankBase s) .one (secondBank labels)
    (bankSize N g (State.sync book)) saved (Store.current first)
  exact .conjIntro (Guard.bank old guard g denied) (.conjIntro (Deep.bank old sound g denied)
    (State.invoke second (Store.advance (Multi.bankBase s) .zero first) (Guard.draw _ _ saved)
      denied (bankValid _ _ _ _ _ _) (bankStart _ _ _ (State.sync book))))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
