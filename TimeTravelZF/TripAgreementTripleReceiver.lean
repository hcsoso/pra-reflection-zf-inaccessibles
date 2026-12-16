import TimeTravelZF.TripAgreementTripleClash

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

/-- All receiver evidence is looked up at the same first occurrence.
The saved suffix is the sole remaining archive premise. -/
def selectedReturn (old : Proof Δ (allRows N p s log y q ctx xs ann refs l))
    (denied : Proof Δ (mem ctx (neg f))) (hit : Proof Δ (mem ctx f))
    (saved : let t := pick ctx ann (neg f)
             let r := pick ctx refs (neg f)
             Proof Δ (allRows N p (view s (Annotation.page t)) log (Annotation.frame t)
               (Env.obj (Annotation.frame t)) (Links.context r) (Annotation.deps t) (notes r) (children r) ms)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let w := Exit.branch (counter t) (Annotation.frame t)
    let note := moved (keyData t) (Annotation.page t) (pick ctx ann f)
    let img := shift (images (pick ctx l f)) (width (Annotation.page t))
    Proof Δ (allRows N p (Mixed.boardFor s t) log w (Env.obj w)
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push note (notes r)) (push (pick ctx refs f) (children r))
      (push (packet note (pick ctx refs f) img) ms)) := by
  have C := fromPending (selectedCall old denied)
  have D := Track.read (Proof.conjLeft C)
  have num := Proof.conjLeft (Proof.conjRight (Proof.conjRight C))
  let t := pick ctx ann (neg f)
  have link := num.symmEq.eqTrans (Vault.Frozen.codeEq
    (Vault.Frozen.branchNumbers (counter t) (Annotation.frame t)).symmEq (.refl _))
  exact resumeClash old hit (currentTicket C) (.conjLeft (useCaller C)) link D.rows
    (.conjRight (.conjRight (.conjRight C))) saved
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
