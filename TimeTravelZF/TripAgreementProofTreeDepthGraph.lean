import TimeTravelZF.TripAgreementProofTreeDepthLogical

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

def atom (w f x : Term n) := node (header f x w .zero) .zero .zero

def atomValid {q : Nat} (lt : q < 5) :
    Proof Δ (Context.usable N p s log w (tagTerm q f) x (atom w (tagTerm q f) x)) :=
  Context.useExact (leaf (positive (by omega)) (.conjIntro (inactive (by omega))
    (.conjIntro (inactive (by omega)) (inactive (by omega)))))

def Running.graph {op q : Nat} {arg : Term n}
    (old : Running Δ driver gate p i g s (Funding.terminal op b ctx) ctx pc w xs
      log stack trees ann refs ms cs)
    (lo : 10 ≤ op) (hi : op < 17) (lt : q < 5)
    (req : Proof Δ (Cert.Vault.supplies graphArgs op b ctx w xs (tagTerm q f) arg))
    (negative : Proof Δ (mem ctx (neg (tagTerm q f)))) :
    Arrival Δ driver gate p i g s log stack trees ctx ann refs cs (tagTerm q f) arg
      (atom w (tagTerm q f) arg) := by
  have path := Store.route (Proof.conjLeft old.sites) old.data negative
  have ret := Denials.useLive path.ret
  have cmd := Cert.Vault.directEmit (p := p) (g := g) (pc := pc)
    (Cert.Vault.graphDispatch _ _ _ _ _ _ _ _ _ lo hi) req path.sel ret
  have tape := old.run.site.sync
  have play := Multi.empty (Proof.conjLeft (Proof.conjRight tape.state))
  have run := Cert.Vault.Special.resume path.jump
    (Multi.sync tape cmd (play.trip ret.guards) (Multi.nonempty _ _))
  exact old.arrive negative (Store.land old.data negative path run
    (Store.invoke old.data negative (atomValid lt)))
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
