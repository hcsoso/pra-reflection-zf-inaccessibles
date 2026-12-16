import TimeTravelZF.TripAgreementTrackMirror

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

def frameEq (e : Proof Δ (.eq t z)) :
    Proof Δ (.eq (Annotation.frame t) (Annotation.frame z)) :=
  mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (e))))))))))

def add (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (ok : Proof Δ (condition N p s log y q (hd d) x t r m (sourceF r) (Annotation.frame t) (tl d))) :
    Proof Δ (allRows N p s log y q (push d ctx) (push x xs) (push t ann) (push r refs)
      (push (packet t r m) ms)) := by
  have E := Proof.refl (Δ := Δ) (packet t r m)
  have et := (Annotation.head E).symmEq
  have er := (Annotation.head (Annotation.tail E)).symmEq
  have em := (Annotation.tail (Annotation.tail E)).symmEq
  have e := transfer (mapOne .leftCode (mapOne .rightCode er)) (frameEq et) (.refl _)
    (repack et er em ok)
  exact .conjIntro (Inputs.extend (.conjLeft old) (give (z := packet t r m) (d := d) e))
    (.conjIntro (Inputs.extend (.conjLeft (.conjRight old)) (mirrorIn false d et))
      (Inputs.extend (.conjRight (.conjRight old)) (mirrorIn true d er)))

def special (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (ok : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (allRows N p s log y q (push (neg g) ctx) (push x xs) (push t ann) (push r refs)
      (push (packet t r m) ms)) := by
  have D := read (Proof.conjLeft ok)
  refine add old (transfer D.source.symmEq D.frame.symmEq (tailEq (.numeral 8) g).symmEq ?_)
  exact .impIntro (.impIntro (PRA.under _ (PRA.under _ ok)))

def ordinary (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (x t r : Term n) (ok : Proof Δ (Formula.eq (hd d) (.numeral 8)).neg) :
    Proof Δ (allRows N p s log y q (push d ctx) (push x xs) (push t ann) (push r refs)
      (push (packet t r .zero) ms)) :=
  add old (.impIntro (.absurd (.impElim (PRA.under _ ok) assumeEq)))

def proofAddress (old : Proof Δ (allRows N p s log y q ctx xs ann refs ms))
    (d x r : Term n) (ok : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (allRows N p s log y q (push d ctx) (push x xs) (push t ann) (push r refs)
      (push (packet t r .zero) ms)) :=
  add old (.impIntro (.impIntro (.absurd (.impElim (PRA.under _ (PRA.under _ ok)) assumeEq))))
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
