import TimeTravelZF.TripAgreementImageScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track.Batch
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Exit Reindex Lowering Placement Funding Annotation
open Vault.Correspondence (agreement)
variable {ctx xs ann refs ms log : Term n}

variable {pc : Term n} {driver : Program 4}

def renderedPresentation (sc : Proof Δ (fitsAt d a)) (eq : Proof Δ (.eq f (rendered a))) :
    ObjectWalk.Scoped.Presentation Δ d f :=
  ⟨TreeScan.Pure.image a, ImageScope.preserve sc, eq.eqTrans (renderOpen a)⟩

def sourceCut (old : Funding.Ready Δ driver p i g s (cutCell f ctx l r) pc w xs)
    (left : Proof Δ (provesAt Library.rule l (push f ctx)))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (sc : Proof Δ (fitsAt (size (Env.obj w)) a)) (eq : Proof Δ (.eq f (rendered a)))
    (rows : Proof Δ (allRows ((source driver).budget p) p s log w (Env.obj w) ctx xs ann refs ms)) :
    let N := (source driver).budget p
    let t := token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let next := Links.add N s g f ctx pc w xs l ann refs log
    Proof Δ (allRows N p (Exit.dst N s g) next w (Env.obj w) (push (neg f) ctx)
      (Exit.saved N s g (Exit.branch pc w) xs) (push t ann) (push ref refs)
      (push (packet t ref (Env.obj w)) ms)) :=
  cut old left live ((renderedPresentation sc eq).check (cutBindings _ _ live)) rows
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
