import TimeTravelZF.TripAgreementTripleReturn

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

def peelReceiver (same : Proof Δ (compatible f h)) (tagged : Proof Δ (.eq (hd h) (.numeral 8)))
    (receiver : Proof Δ (ObjectWalk.Joint.valid h f s m q)) :
    Proof Δ (ObjectWalk.Joint.valid (tl h) (tl f) s m q) := by
  have tagF := (Proof.conjLeft (Links.weak same)).eqTrans tagged
  have left := changeRight (tagShape tagged) (ObjectWalk.Reverse.flipValid receiver)
  exact ObjectWalk.Joint.neg (changeRight (tagShape tagF) (ObjectWalk.Reverse.flipValid left))

def returnedHead (old : Proof Δ (entryAt N p s log y q f x b c w))
    (ticket : Proof Δ (Mixed.ticket N p s f z t))
    (same : Proof Δ (compatible f h)) (num : Proof Δ (agreement y v f h))
    (rows : Proof Δ (ObjectWalk.Mixed.ready s t k u m))
    (receiver : Proof Δ (ObjectWalk.Joint.valid h f s m q)) :
    Proof Δ (entryAt N p (Mixed.boardFor s t) log v u h (sent (origin t) x)
      (moved (keyData t) (Annotation.page t) b) c (shift w (width (Annotation.page t)))) := by
  let P := Formula.eq (hd h) (.numeral 8)
  let Q := Formula.eq (Annotation.left (moved (keyData t) (Annotation.page t) b)) .zero
  have tagH : Proof (P :: Δ) P := assumeEq
  have tagF := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tagH
  have addr : Proof (Q :: P :: Δ) Q := assumeEq
  have original := (PRA.under Q (PRA.under P
    (Proof.conjLeft (movedHeader (Δ := Δ) (keyData t) (Annotation.page t) b)).symmEq)).eqTrans addr
  have C := Proof.impElim (PRA.under Q (Proof.impElim (PRA.under P old) tagF)) original
  have recv := peelReceiver (PRA.under P same) tagH (PRA.under P receiver)
  have obj := ObjectWalk.Triple.atReturn (PRA.under Q (PRA.under P rows)) (PRA.under Q recv)
    (Proof.conjRight (Proof.conjRight (Proof.conjRight C)))
  have paid := payEntry old (Proof.conjRight ticket) (withinSelf _)
  have movedCall := Proof.impElim (PRA.under Q (Proof.impElim (PRA.under P paid) tagF)) addr
  exact .impIntro (.impIntro (changeBody (PRA.under Q (PRA.under P same))
    (PRA.under Q (PRA.under P num)) (PRA.under Q tagH) movedCall obj))
end Track.Batch

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
