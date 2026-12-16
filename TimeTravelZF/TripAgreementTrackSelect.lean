import TimeTravelZF.TripAgreementTrackExtend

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

def decode (ok : Proof Δ (row testAt (baseAt N p s log y q) (neg g) x z))
    (et : Proof Δ (.eq t (noteAt z))) (er : Proof Δ (.eq r (refAt z)))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) :
    Proof Δ (caller N p s log (sourceF r) x t r (Annotation.frame t) (images z) g y q) := by
  have h := transfer (mapOne .leftCode (mapOne .rightCode er.symmEq)) (frameEq et.symmEq)
    (tailEq (.numeral 8) g) (repack et.symmEq er.symmEq (.refl _) (take ok))
  exact .impElim (.impElim h (headEq _ _)) zero

def selectedCall (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (hit : Proof Δ (mem ctx (neg g)))
    (zero : Proof Δ (.eq (Annotation.left (pick ctx ann (neg g))) .zero)) :
    let r := pick ctx refs (neg g)
    let t := pick ctx ann (neg g)
    Proof Δ (pending N p s log ctx xs ann refs (pos ctx (neg g))
      (sourceF r) (pick ctx xs (neg g)) t r (Annotation.frame t)
      (images (pick ctx ms (neg g))) g y q) := by
  have X := Inputs.select (Proof.conjLeft old) hit
  have A := Inputs.select (Proof.conjLeft (Proof.conjRight old)) hit
  have R := Inputs.select (Proof.conjRight (Proof.conjRight old)) hit
  have et := mirrorOut (Proof.conjRight (Proof.conjRight A))
  have er := mirrorOut (Proof.conjRight (Proof.conjRight R))
  exact .conjIntro (Reindex.search hit) (.conjIntro (.conjLeft X) (.conjIntro (.conjLeft A)
    (.conjIntro (.conjLeft R) (decode (.conjRight (.conjRight X)) et er zero))))
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
