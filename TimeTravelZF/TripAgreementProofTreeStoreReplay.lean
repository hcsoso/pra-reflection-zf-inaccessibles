import TimeTravelZF.TripAgreementProofTreeStoreRoute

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
namespace Store
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

open Exit (neg selected)
open Inputs (pick)
open Cert (sent)
open Annotation (keyData markData markDot keyDot)
open Reindex Lowering Placement Funding
variable {gate : Program 1} {driver : Program 4}

def landingAt (Δ : List (Formula n)) (driver : Program 4) (gate : Program 1)
    (p i g s log stack trees ctx ann refs cs f arg c : Term n) :=
  Landing Δ driver gate p i g s log stack trees (pick ctx ann (neg f)) (pick ctx refs (neg f))
    arg (.binary Path.Copy.applyCode (pick ctx cs (neg f)) c)

variable (sites : Proof Δ (Mixed.sites gate log))
  (old : Proof Δ (state ((source driver).budget p) p s log stack trees y ctx xs ann refs ms cs))
include sites old

def clashStep (tape : Synced Δ driver p i g s (Reindex.child (clashAddr f ctx) pc y xs))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    landingAt Δ driver gate p i g s log stack trees ctx ann refs cs f (pick ctx xs f) (pick ctx cs f) := by
  have path := route sites old denied
  have arg := Proof.conjLeft (Inputs.select (current old) hit)
  exact land old denied path (Cert.Vault.Special.clash tape path.sel arg path.ret path.jump)
    (invoke old denied (Context.select (current old) hit))

def splitStep (tape : Synced Δ driver p i g s (Reindex.child (TreeScan.terminal f h ctx) pc y xs))
    (left : Proof Δ (mem ctx f)) (right : Proof Δ (mem ctx h))
    (denied : Proof Δ (mem ctx (neg (joinCode 9 f h)))) :
    landingAt Δ driver gate p i g s log stack trees ctx ann refs cs (joinCode 9 f h)
      (Cert.Vault.pairArg ctx xs f h) (joined y ctx xs cs f h) := by
  have path := route sites old denied
  exact land old denied path (Cert.Vault.Special.split tape path.sel path.ret path.jump)
    (atSplit old left right denied)

open Library.Encode Source.Quote

def numberStep (A : F) (b : Num) (tape : Synced Δ driver p i g s
    (Reindex.child (unaryCell 9 (pair (val (form A)) (val (num b))) ctx l) pc y xs))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.instN b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (val (form A)))))) :
    landingAt Δ driver gate p i g s log stack trees ctx ann refs cs (tagTerm 11 (val (form A)))
      (Cert.Vault.numArg y (val (num b)) ctx xs l)
      (NumericLift.packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))) := by
  have path := route sites old denied
  exact land old denied path (Cert.Vault.Special.instanceN tape path.sel path.ret path.jump)
    (NumericLift.atInstance A b old prem hit denied)

def objectStep (A : F) (b o : Nat) (lt : b < o) (tape : Synced Δ driver p i g s
    (Reindex.child (unaryCell 7 (pair (val (form A)) (val (lit b))) ctx l) pc y xs))
    (sizeOk : Proof Δ (Internal.lower (size (Env.obj y)) (.numeral o)))
    (edges : Proof Δ (live s y))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.inst b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 10 (val (form A)))))) :
    landingAt Δ driver gate p i g s log stack trees ctx ann refs cs (tagTerm 10 (val (form A)))
      (Cert.Vault.instArg y (val (lit b)) ctx xs l)
      (ObjectLift.packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))) := by
  have path := route sites old denied
  have inside : Proof Δ (inRange (Env.obj y) (val (lit b))) :=
    replaceBound (.refl _) (mapOne .succ (numeralEquation args b).symmEq)
      (extendBound sizeOk (Raise.numeralLe (b+1) o lt))
  exact land old denied path (Cert.Vault.Special.instanceAt tape path.sel path.ret path.jump)
    (ObjectLift.atInstance A b old inside edges prem hit denied)
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
