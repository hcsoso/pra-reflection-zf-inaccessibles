import TimeTravelZF.TripAgreementTriplePagesStore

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
namespace Pages
variable {stack pc orig : Term n}

/-- The active row comparison and all previously saved comparisons
must refer to the same history. -/
def state (N p s log stack w ctx xs ann refs ms : Term n) :=
  Formula.conj (valid N p s log stack) (allRows N p s log w (Env.obj w) ctx xs ann refs ms)

def start (N p s w : Term n) :
    Proof Δ (state N p s .zero .zero w .zero .zero .zero .zero .zero) :=
  .conjIntro (initial N p s) (Batch.empty _ _ _ _ _ _)

variable {driver : Program 4}
def atSourceCut (old : Funding.Ready Δ driver p i g s (cutCell f ctx l r) pc w xs)
    (left : Proof Δ (provesAt Library.rule l (push f ctx)))
    (live : Proof Δ (Env.live (count s) (Env.obj w)))
    (sc : Proof Δ (fitsAt (size (Env.obj w)) a)) (eq : Proof Δ (.eq f (rendered a)))
    (rows : Proof Δ (state ((source driver).budget p) p s log stack w ctx xs ann refs ms)) :
    let N := (source driver).budget p
    let t := token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let next := Links.add N s g f ctx pc w xs l ann refs log
    Proof Δ (state N p (Exit.dst N s g) next (snoc stack ms) w (push (neg f) ctx)
      (Exit.saved N s g (Exit.branch pc w) xs) (push t ann) (push ref refs)
      (push (packet t ref (Env.obj w)) ms)) :=
  .conjIntro (store g f pc l (.conjLeft rows) (.conjRight rows))
    (sourceCut old left live sc eq (.conjRight rows))

def atClash (old : Proof Δ (state N p s log stack y ctx xs ann refs l))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let ms := Env.get stack (number r)
    let w := Exit.branch (counter t) (Annotation.frame t)
    let note := moved (keyData t) (Annotation.page t) (pick ctx ann f)
    let img := shift (images (pick ctx l f)) (width (Annotation.page t))
    Proof Δ (state N p (Mixed.boardFor s t) log stack w
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push note (notes r)) (push (pick ctx refs f) (children r))
      (push (packet note (pick ctx refs f) img) ms)) := by
  have C := fromPending (selectedCall (Proof.conjRight old) denied)
  have D := Track.read (Proof.conjLeft C)
  have saved := fetch (Proof.conjLeft old) D.acc.index
  exact .conjIntro (trip _ _ _ _ _ _ (.conjLeft old))
    (selectedReturn (.conjRight old) denied hit saved)
end Pages
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
