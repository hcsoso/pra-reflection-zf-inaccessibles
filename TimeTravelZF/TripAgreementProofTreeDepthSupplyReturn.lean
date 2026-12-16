import TimeTravelZF.TripAgreementProofTreeDepthSupply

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

namespace Bank

def bodyTree (w a b m k x : Term n) :=
  let row := trace m k
  let v := Env.extended false w (plus m k)
  let f := joinCode 1 .zero (plus a .one)
  let h := joinCode 5 b .zero
  let l := tagTerm 1 (push (owner x) row)
  let r := tagTerm 1 row
  let body := pairProof v f h l r (atom v f l) (atom v h r)
  node (header (Row.supply a b) (argument m k x) w .zero) body .zero

def topBound (N s a k : Term n) :
    Proof Δ (validAt (count (output N s a (.unary .succ k))) (plus (count s) k)) := by
  have seq := outputCount (Δ := Δ) N s a (.unary .succ k)
  exact extendBound (fitOfGap seq.symmEq)
    (replaceBound (addSucc _ _).symmEq (.refl _) (withinSelf _))

def issued (N p s log w a b k x : Term n) :
    Proof Δ (Context.usable N p (output N s (base x) (.unary .succ k)) log w (Row.supply a b)
      (argument (count s) k x) (bodyTree w a b (count s) k x)) :=
  Context.useExact (packObject .zero .zero (drawDiagonal _ _ _ _ (topBound _ _ _ _))
    (combine .zero (Row.positiveLeaf (q := 1) (by decide)) (Row.positiveLeaf (q := 5) (by decide))))
end Bank

def Running.supply (old : Running Δ driver gate p i g s (Funding.terminal 23 (pair a b) ctx)
    ctx pc w xs log stack trees ann refs ms cs)
    (denied : Proof Δ (mem ctx (neg (Row.supply a b))))
    (safe : Proof Δ (Bank.safe s (Bank.tokenAt ctx xs a))) :
    let entry := Bank.tokenAt ctx xs a
    let k := Term.binary numberAt w b
    let length := Term.unary .succ k
    let next := output ((source driver).budget p) s (Bank.base entry) length
    Arrival Δ driver gate p i (push (action (Bank.base entry) length) g) next log stack trees
      ctx ann refs cs (Row.supply a b) (Bank.argument (count s) k entry)
      (Bank.bodyTree w a b (count s) k entry) := by
  have path := Store.route (Proof.conjLeft old.sites) old.data denied
  have tape := Bank.step (pc := pc) (w := w) old.run.site.sync
    (enough old.run.funds.localBound) safe path.sel path.ret
  exact afterDraw old.sites old.past
    (Store.advance (Bank.base (Bank.tokenAt ctx xs a)) (.binary numberAt w b) old.data)
    denied (Bank.issued _ _ _ _ _ _ _ _ _) (Cert.Vault.Special.resume path.jump tape)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
