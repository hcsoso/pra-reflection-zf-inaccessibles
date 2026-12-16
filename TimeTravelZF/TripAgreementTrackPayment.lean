import TimeTravelZF.TripAgreementTrackNumericRows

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

def entryAt (N p s log y q g x t r m : Term n) :=
  condition N p s log y q (hd g) x t r m (sourceF r) (Annotation.frame t) (tl g)

def entryOf (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (hit : Proof Δ (mem ctx g)) :
    Proof Δ (entryAt N p s log y q g (pick ctx xs g) (pick ctx ann g) (pick ctx refs g)
      (images (pick ctx ms g))) := by
  have X := Inputs.select (Proof.conjLeft old) hit
  have A := Inputs.select (Proof.conjLeft (Proof.conjRight old)) hit
  have R := Inputs.select (Proof.conjRight (Proof.conjRight old)) hit
  have et := (mirrorOut (Proof.conjRight (Proof.conjRight A))).symmEq
  have er := (mirrorOut (Proof.conjRight (Proof.conjRight R))).symmEq
  exact transfer (mapOne .leftCode (mapOne .rightCode er)) (frameEq et) (.refl _)
    (repack et er (.refl _) (take (Proof.conjRight (Proof.conjRight X))))

/-- The grade of a denied argument already includes the extra unit
needed to transport the ticket. The caller may use a renamed body. -/
def payment (bound : Proof Δ (Internal.lower (Denials.rank f) (Denials.rank g)))
    (tagged : Proof Δ (.eq (hd g) (.numeral 8)))
    (same : Proof Δ (compatible h (tl g))) :
    Proof Δ (Internal.lower (Denials.rank f) (required h)) := by
  have e := (mapOne gradeCode (tagShape tagged)).eqTrans
    ((Denials.negRank _).eqTrans (mapOne .succ (Proof.conjRight same).symmEq))
  exact replaceBound (.refl _) e bound

def movedHeader (a u t : Term n) :
    Proof Δ (.conj (.eq (Annotation.left (moved a u t)) (Annotation.left t))
      (.eq (Annotation.frame (moved a u t)) (Annotation.frame t))) :=
  Support.Check.header (plus (width u) (Annotation.keyDot t)) (plus (width u) (Annotation.markDot t))
    (Annotation.origin t) (copy (Annotation.keyData t) (width u) (cap a))
    (copy (Annotation.markData t) (width u) (cap a)) (Annotation.page t) (Annotation.pivot t)
    (Annotation.counter t) (Annotation.left t) (Annotation.frame t) (Annotation.deps t)

def payEntry (old : Proof Δ (entryAt N p s log k q g x t r m))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (bound : Proof Δ (Internal.lower (Denials.rank f) (Denials.rank g))) :
    Proof Δ (entryAt N p (result s a d u v j z) log k (shift q (width u)) g
      (sent j x) (moved a u t) r (shift m (width u))) := by
  have e := movedHeader (Δ := Δ) a u t
  let P := Formula.eq (hd g) (.numeral 8)
  let Q := Formula.eq (Annotation.left (moved a u t)) .zero
  have tagG : Proof (P :: Δ) P := assumeEq
  have addr : Proof (Q :: P :: Δ) Q := assumeEq
  have zero := (PRA.under Q (PRA.under P (Proof.conjLeft e).symmEq)).eqTrans addr
  have C := Proof.impElim (PRA.under Q (Proof.impElim (PRA.under P old) tagG)) zero
  have paid := payment (PRA.under Q (PRA.under P bound)) (PRA.under Q tagG)
    (Proof.conjLeft (Proof.conjRight C))
  refine transfer (.refl _) (Proof.conjRight e).symmEq (.refl _) (.impIntro (.impIntro ?_))
  exact copyCaller C (PRA.under Q (PRA.under P call)) paid
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
