import TimeTravelZF.TripAgreementTrackContext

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

open Vault.Correspondence (agreement)

def changeRight (eq : Proof Δ (.eq g h)) (old : Proof Δ (ObjectWalk.Joint.valid f g s m q)) :
    Proof Δ (ObjectWalk.Joint.valid f h s m q) := by
  have e := mapTwo .pairCode (Proof.refl (pair f f)) (mapTwo .pairCode eq.symmEq eq.symmEq)
  exact .conjIntro ((mapTwo (paramCourse ObjectWalk.step) e (.refl _)).eqTrans (.conjLeft old))
    ((mapTwo (paramCourse ObjectWalk.step) e (.refl _)).eqTrans (.conjRight old))

/-- The rename starts at the entire denial. Its recursive call on the
body can retain a different allowance from a fresh call on the body. -/
def liftBody (a : Term n) (tagged : Proof Δ (.eq (hd (.unary Commute.targetLift d)) (.numeral 8)))
    (old : Proof Δ (ObjectWalk.Joint.valid f (tl d) s m q)) :
    Proof Δ (ObjectWalk.Joint.valid f (tl (.unary Commute.targetLift d)) s m (push a q)) := by
  have before := (Proof.conjLeft (Links.weak (Vault.liftCompatible d))).eqTrans tagged
  have whole := changeRight (tagShape before).symmEq (ObjectWalk.Reverse.negate old)
  exact ObjectWalk.Joint.neg (changeRight (tagShape tagged) (liftFormula a whole))

def changeBody (same : Proof Δ (compatible d h)) (link : Proof Δ (agreement y v d h))
    (tagged : Proof Δ (.eq (hd h) (.numeral 8)))
    (old : Proof Δ (caller N p s log f x t r w m (tl d) y q))
    (live : Proof Δ (ObjectWalk.Joint.valid f (tl h) s m u)) :
    Proof Δ (caller N p s log f x t r w m (tl h) v u) := by
  have A := Proof.conjRight old
  have num := Proof.impElim (Vault.Dynamic.deniedLink same link) tagged
  exact .conjIntro (.conjLeft old) (.conjIntro (Links.join (.conjLeft A) (Links.peel same tagged))
    (.conjIntro ((Proof.conjLeft (Proof.conjRight A)).eqTrans num.symmEq) live))

def transform (same : Proof Δ (compatible d h)) (link : Proof Δ (agreement y v d h))
    (body : ∀ {Γ : List (Formula n)} {F M : Term n},
      Proof Γ (.eq (hd h) (.numeral 8)) →
      Proof Γ (ObjectWalk.Joint.valid F (tl d) s M q) →
      Proof Γ (ObjectWalk.Joint.valid F (tl h) s M u))
    (old : Proof Δ (row testAt (baseAt N p s log y q) d x z)) :
    Proof Δ (row testAt (baseAt N p s log v u) h x z) := by
  let P := Formula.eq (hd h) (.numeral 8)
  let Q := Formula.eq (Annotation.left (noteAt z)) .zero
  have tagH : Proof (P :: Δ) P := assumeEq
  have tagD := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tagH
  have prior := Proof.impElim (PRA.under P (take old)) tagD
  have C := Proof.impElim (PRA.under Q prior) assumeEq
  refine give (.impIntro (.impIntro ?_))
  exact changeBody (PRA.under Q (PRA.under P same)) (PRA.under Q (PRA.under P link))
    (PRA.under Q tagH) C (body (PRA.under Q tagH) (.conjRight (.conjRight (.conjRight C))))

def liftRow (a : Term n) (old : Proof Δ (row testAt (baseAt N p s log y q) d x z)) :
    Proof Δ (row testAt (baseAt N p s log (Env.extended false y a) (push a q))
      (.unary Commute.targetLift d) x z) :=
  transform (Vault.liftCompatible _) (Vault.Dynamic.lifting _ _ _) (fun tagH => liftBody a tagH) old
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
