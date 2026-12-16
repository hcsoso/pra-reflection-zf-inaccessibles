import TimeTravelZF.TripAgreementTrackPayment

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

variable {destCtx vals notes' kids saved : Term n}

def sendEntry (old : Proof Δ (allRows N p s log k q ctx xs ann refs ms))
    (hit : Proof Δ (mem ctx g))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (bound : Proof Δ (Internal.lower (Denials.rank f) (Denials.rank g))) :
    Proof Δ (entryAt N p (result s a d u v j z) log k (shift q (width u)) g
      (sent j (pick ctx xs g)) (moved a u (pick ctx ann g)) (pick ctx refs g)
      (shift (images (pick ctx ms g)) (width u))) :=
  payEntry (entryOf old hit) call bound

def clashHead (old : Proof Δ (allRows N p s log k q ctx xs ann refs ms))
    (hit : Proof Δ (mem ctx f))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l)) :
    Proof Δ (entryAt N p (result s a d u v j z) log k (shift q (width u)) f
      (sent j (pick ctx xs f)) (moved a u (pick ctx ann f)) (pick ctx refs f)
      (shift (images (pick ctx ms f)) (width u))) :=
  sendEntry old hit call (withinSelf _)

def splitHeads (old : Proof Δ (allRows N p s log k q ctx xs ann refs ms))
    (L : Proof Δ (mem ctx g)) (R : Proof Δ (mem ctx h))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key (joinF g h) l)) :
    let out := result s a d u v j z
    let next := shift q (width u)
    Proof Δ (.conj
      (entryAt N p out log k next g (sent j (pick ctx xs g)) (moved a u (pick ctx ann g))
        (pick ctx refs g) (shift (images (pick ctx ms g)) (width u)))
      (entryAt N p out log k next h (sent j (pick ctx xs h)) (moved a u (pick ctx ann h))
        (pick ctx refs h) (shift (images (pick ctx ms h)) (width u)))) :=
  .conjIntro (sendEntry old L call (.conjLeft (Cert.componentBounds _ _)))
    (sendEntry old R call (.conjRight (Cert.componentBounds _ _)))

def instanceHead (old : Proof Δ (allRows N p s log k q ctx xs ann refs ms))
    (hit : Proof Δ (mem ctx g)) (same : Proof Δ (compatible f g)) (idx : Nat)
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key (tagTerm (10+idx) f) l)) :
    Proof Δ (entryAt N p (result s a d u v j z) log k (shift q (width u)) g
      (sent j (pick ctx xs g)) (moved a u (pick ctx ann g)) (pick ctx refs g)
      (shift (images (pick ctx ms g)) (width u))) :=
  sendEntry old hit call (replaceBound (Denials.binderRank idx f).symmEq (.conjRight same) (withinSelf _))
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
