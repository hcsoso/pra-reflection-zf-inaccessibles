import TimeTravelZF.CertificateInertBinary

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Inert
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (open4 open5 openForm)

def node4 (sub : Bool) (m d x : Term n) : Case sub m d (cons (.numeral 4) x) (formClaim sub) := by
  intro Γ ih
  let z := cons (.numeral 4) x
  let w := d
  let H := well w z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have q := depthAt (Δ := H :: Γ) Sentence.step z w
  have e := prior (MP.right (sourceAt Sentence.step z w))
    (unaryComp .succ _ (env Sentence.step z w) q) (WidthScan.deeper w (rightBound _ _))
  have child := e.symmEq.eqTrans (open4 ok)
  have r := (use sub (PRA.under H ih)
    (WidthScan.deeper d (rightBound (.numeral 4) x))).conjRight.conjRight
  have k := r.impElim child
  exact .impIntro ((Walk.Action.binder (op sub m) 3 (by decide) d _).eqTrans
    (mapTwo .nodeCode (.refl _) k))

def node5 (sub : Bool) (m d x : Term n) : Case sub m d (cons (.numeral 5) x) (formClaim sub) := by
  intro Γ ih
  let z := cons (.numeral 5) x
  let w := d
  let H := well w z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have q := depthAt (Δ := H :: Γ) Sentence.step z w
  have e := prior (MP.right (sourceAt Sentence.step z w))
    (unaryComp .succ _ (env Sentence.step z w) q) (WidthScan.deeper w (rightBound _ _))
  have child := e.symmEq.eqTrans (open5 ok)
  have r := (use sub (PRA.under H ih)
    (WidthScan.deeper d (rightBound (.numeral 5) x))).conjRight.conjRight
  have k := r.impElim child
  exact .impIntro ((Walk.Action.binder (op sub m) 4 (by decide) d _).eqTrans
    (mapTwo .nodeCode (.refl _) k))

def formCase (sub : Bool) (m d x : Term n) : Case sub m d x (formClaim sub) :=
  dispatch sub Sentence.valid .form Sentence.step Assembly.select openForm
    (fun _ _ => route sub 0 (node0 sub _ _ _) (route sub 1 (node1 sub _ _ _) (route sub 2 (node2 sub _ _ _)
      (route sub 3 (node3 sub _ _ _) (route sub 4 (node4 sub _ _ _) (route sub 5 (node5 sub _ _ _) (reject sub))))))) x

def localStep (sub : Bool) : (Local sub) := fun {_} m d x {_} h =>
  .conjIntro (termCase sub m d x h) (.conjIntro (listCase sub m d x h) (formCase sub m d x h))

end TimeTravelZF.Arithmetic.Certificate.Inert