import TimeTravelZF.TripAgreementTripleHead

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

/-- The incoming proof is selected in the live context. The tail is
read on the saved page. No comparison in the new context is assumed. -/
def resumeClash (old : Proof Δ (allRows N p s log y q ctx xs ann refs l))
    (hit : Proof Δ (mem ctx f)) (ticket : Proof Δ (Mixed.ticket N p s f z t))
    (site : Proof Δ (pointsTo log (size log) f t r))
    (num : Proof Δ (agreement y (Exit.branch (counter t) (Annotation.frame t)) f (sourceF r)))
    (rows : Proof Δ (ObjectWalk.Mixed.ready s t k (Env.obj (Annotation.frame t)) m))
    (receiver : Proof Δ (ObjectWalk.Joint.valid (sourceF r) f s m q))
    (saved : Proof Δ (allRows N p (view s (Annotation.page t)) log (Annotation.frame t)
      (Env.obj (Annotation.frame t)) (Links.context r) (Annotation.deps t) (notes r) (children r) ms)) :
    let w := Exit.branch (counter t) (Annotation.frame t)
    let note := moved (keyData t) (Annotation.page t) (pick ctx ann f)
    let img := shift (images (pick ctx l f)) (width (Annotation.page t))
    Proof Δ (allRows N p (Mixed.boardFor s t) log w (Env.obj w)
      (push (sourceF r) (Links.context r))
      (push (sent (origin t) (pick ctx xs f)) (Annotation.deps t))
      (push note (notes r)) (push (pick ctx refs f) (children r))
      (push (packet note (pick ctx refs f) img) ms)) := by
  have head := returnedHead (entryOf old hit) ticket (.conjRight (.conjRight site)) num rows receiver
  have e := branchObjects (Δ := Δ) (counter t) (Annotation.frame t)
  refine returnPage _ saved (.impIntro (.impIntro ?_))
  have C := Proof.impElim (PRA.under _ (Proof.impElim (PRA.under _ head) assumeEq)) assumeEq
  have O := Proof.conjRight (Proof.conjRight (Proof.conjRight C))
  have eq := PRA.under (Formula.eq (Annotation.left (moved (keyData t) (Annotation.page t)
    (pick ctx ann f))) .zero) (PRA.under (Formula.eq (hd (sourceF r)) (.numeral 8)) e)
  exact .conjIntro (.conjLeft C) (.conjIntro (.conjLeft (.conjRight C))
    (.conjIntro (.conjLeft (.conjRight (.conjRight C)))
      (.conjIntro (ObjectWalk.Pass.bindings (.refl _) eq (.conjLeft O))
        (ObjectWalk.Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) eq (.refl .one))
          (.conjRight O)))))
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
