import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumEmit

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

namespace Minimum.Build

def trip {arg : Term n} (A : F) (t : Num)
    (old : Synced Δ driver p i g s (Multi.leaf 26 (operands A t a) ctx pc w xs))
    (room : Proof Δ (Reindex.room s))
    (safe : Proof Δ (Mixed.sites gate log))
    (store : Proof Δ (Store.state ((source driver).budget p) p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg (goal A))))
    (plan : let N := (source driver).budget p
            let batch := Birth.tape (Anchor.index s g) (lengthTwo (Truth.value w t))
            Proof Δ (.eq (.ternary emit N p (Anchor.packed g s
              (Multi.leaf 26 (operands A t a) ctx pc w xs)))
              (.ternary afterCode N (pair (tableAt p) (.unary .succ s))
                (pair batch (pair (pick ctx xs (neg (goal A))) arg))))) :
    let k := Truth.value w t
    let x := Anchor.index s g
    let note := pick ctx ann (neg (goal A))
    Synced Δ driver p (.unary .succ i)
      (Mixed.traceFor (push (Birth.action x (lengthTwo k)) g) note)
      (Mixed.boardFor (post ((source driver).budget p) s x k) note)
      (Mixed.nextFor note arg) := by
  have path := Store.route safe store denied
  have ok := Proof.conjLeft (Proof.conjRight old.state)
  have pos := Proof.succNotZero (Δ := Δ) (.unary .succ (Truth.value w t))
  have play := (Multi.empty ok).draw (Anchor.ready (Proof.conjRight ok) room) pos
  have ret := Birth.positiveReturn (Anchor.index s g) (Denials.unpack (.conjLeft path.ret))
    (Denials.positive _) pos
  have change := (Exit.getEq (Proof.conjLeft (Inputs.select (Store.current store) denied))).symmEq.eqTrans
    (Exit.getEq path.sel)
  have plan' := plan.eqTrans (mapThree afterCode (.refl _) (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode change (.refl _))))
  exact Cert.Vault.Special.resume path.jump (Multi.finish old play ret plan')

end Minimum.Build

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
