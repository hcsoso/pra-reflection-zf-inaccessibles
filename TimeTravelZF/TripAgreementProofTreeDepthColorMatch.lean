import TimeTravelZF.TripAgreementProofTreeDepthColorPicture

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
namespace Color
open Ledger (related)

namespace Picture

def identical (i : Term n) (e : Proof Δ (.eq (dots s) (dots t))) : Proof Δ (related s i t i) := by
  have p := mapTwo getDefault e (.refl i)
  exact .conjIntro (mapOne .leftCode p) (mapOne .leftCode (mapOne .rightCode p))

def changePage (e : Proof Δ (.eq u v)) (h : Proof Δ (link s u i j)) :
    Proof Δ (link s v i j) := by
  have points := (Archive.points (Δ := Δ) s v).eqTrans
    ((mapOne .leftCode e.symmEq).eqTrans (Archive.points s u).symmEq)
  exact .conjIntro (replaceBound (mapOne Lists.size (mapOne .leftCode e)) (.refl _) (.conjLeft h))
    (.conjIntro (.conjLeft (.conjRight h))
      (Ledger.transitive (identical i points) (.conjRight (.conjRight h))))

def image (h : Proof Δ (valid s d)) (past : Proof Δ (Travel.slot (fst s) (Travel.stamp d) u)) :
    Image Δ s u d := by
  intro P i lt
  exact changePage (PRA.under P (Inputs.value past)) (read (PRA.under P h) lt)

def paired (left : Proof Δ (valid (view s u) v)) (right : Proof Δ (valid s a))
    (time : Proof Δ (.eq (Travel.stamp v) (Travel.stamp a))) : Paired Δ s u v a := by
  have e : Proof Δ (.eq (page (view s u) v) (page s a)) :=
    mapTwo getDefault (pairFields.left _ _) time
  have ds := (Archive.points (Δ := Δ) (view s u) (page (view s u) v)).eqTrans
    ((mapOne .leftCode e).eqTrans (Archive.points s (page s a)).symmEq)
  intro P i l r
  have x := Proof.conjRight (read (PRA.under P left) l)
  have y := Proof.conjRight (read (PRA.under P right) r)
  exact .conjIntro (replaceBound (mapOne Lists.size (Archive.points s u)) (.refl _) (.conjLeft x))
    (.conjIntro (.conjLeft y) (Ledger.transitive (Ledger.reverse (.conjRight x))
      (Ledger.transitive (identical i (PRA.under P ds)) (.conjRight y))))

end Picture
end Color
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
