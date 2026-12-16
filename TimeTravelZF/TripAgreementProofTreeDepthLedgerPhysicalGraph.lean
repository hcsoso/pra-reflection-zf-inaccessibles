import TimeTravelZF.TripAgreementProofTreeDepthLedgerPhysicalLookup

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

namespace Physical

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (good : Proof Δ (aligned s ctx xs cs)) (board : Proof Δ (Floyd.physical s))
include old

def reflexive (diag : Diagonal Δ s) (denied : Proof Δ (mem ctx (neg (joinCode 0 a a)))) :
    Proof Δ (ok s (atom w (joinCode 0 a a) Cert.Vault.pathArg)) :=
  leaf (by decide) (equality (forward (diag (.conjLeft
    (Facts.deniedPair (idx := 0) old (by decide) denied)))))

include good

def edge (hit : Proof Δ (mem ctx (joinCode 1 a b))) :
    Proof Δ (ok s (atom w (joinCode 2 a b) Cert.Vault.pathArg)) :=
  leaf (by decide) (order (lookupMember old good hit))

def cover (hit : Proof Δ (mem ctx (joinCode 2 a b))) :
    Proof Δ (ok s (atom w (joinCode 1 a b) (Exit.get ctx xs (tagTerm 3 b)))) :=
  leaf (by decide) (membership (lookupOrder old good hit))

include board

def trans (l : Proof Δ (mem ctx (joinCode 2 a b))) (r : Proof Δ (mem ctx (joinCode 2 b c))) :
    Proof Δ (ok s (atom w (joinCode 2 a c) Cert.Vault.pathArg)) :=
  leaf (by decide) (order (Floyd.orderTrans (.conjLeft board)
    (lookupOrder old good l) (lookupOrder old good r)))

def eqCoord (l : Proof Δ (mem ctx (joinCode 0 a b))) (r : Proof Δ (mem ctx (joinCode 0 a c))) :
    Proof Δ (ok s (atom w (joinCode 0 b c) Cert.Vault.pathArg)) :=
  leaf (by decide) (equality (Floyd.sameTrans (.conjLeft board)
    (Floyd.Symmetry.reverse (.conjLeft (.conjRight board)) (lookupSame old good l))
    (lookupSame old good r)))

def eqMember (eq : Proof Δ (mem ctx (joinCode 0 a b))) (hit : Proof Δ (mem ctx (joinCode 1 b c))) :
    Proof Δ (ok s (atom w (joinCode 1 a c) (Exit.get ctx xs (joinCode 1 b c)))) :=
  leaf (by decide) (membership (Floyd.replaceLeft board (lookupSame old good eq)
    (lookupMember old good hit)))

def eqContainer (eq : Proof Δ (mem ctx (joinCode 0 a b))) (hit : Proof Δ (mem ctx (joinCode 1 c b))) :
    Proof Δ (ok s (atom w (joinCode 1 c a) (Exit.get ctx xs (joinCode 1 c b)))) :=
  leaf (by decide) (membership (Floyd.replaceRight board (lookupMember old good hit)
    (Floyd.Symmetry.reverse (.conjLeft (.conjRight board)) (lookupSame old good eq))))

end Physical
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
