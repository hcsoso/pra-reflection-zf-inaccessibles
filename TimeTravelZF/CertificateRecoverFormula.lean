import TimeTravelZF.CertificateRecoverBinary

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Recover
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

def node4 (m d x : Term n) : Case m d (cons (.numeral 4) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 4) x
  let w := room m d
  let H := well w z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have q := depthAt (Δ := H :: Γ) Sentence.step z w
  have e := prior (MP.right (sourceAt Sentence.step z w))
    (unaryComp .succ _ (env Sentence.step z w) q) (WidthScan.deeper w (rightBound _ _))
  have child := e.symmEq.eqTrans (open4 ok)
  have r := (use (PRA.under H ih)
    (WidthScan.deeper d (rightBound (.numeral 4) x))).conjRight.conjRight
  have k := r.impElim ((mapTwo Sentence.valid (.refl _) (addSucc m d)).eqTrans child)
  exact .impIntro ((instForm d
    (Walk.Action.binder .shift 3 (by decide) (.unary .succ d) x)).eqTrans
    ((Walk.Action.binder (.inst fresh) 3 (by decide) d _).eqTrans
      (mapTwo .nodeCode (.refl _) k)))

def node5 (m d x : Term n) : Case m d (cons (.numeral 5) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 5) x
  let w := room m d
  let H := well w z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have q := depthAt (Δ := H :: Γ) Sentence.step z w
  have e := prior (MP.right (sourceAt Sentence.step z w))
    (unaryComp .succ _ (env Sentence.step z w) q) (WidthScan.deeper w (rightBound _ _))
  have child := e.symmEq.eqTrans (open5 ok)
  have r := (use (PRA.under H ih)
    (WidthScan.deeper d (rightBound (.numeral 5) x))).conjRight.conjRight
  have k := r.impElim ((mapTwo Sentence.valid (.refl _) (addSucc m d)).eqTrans child)
  exact .impIntro ((instForm d
    (Walk.Action.binder .shift 4 (by decide) (.unary .succ d) x)).eqTrans
    ((Walk.Action.binder (.inst fresh) 4 (by decide) d _).eqTrans
      (mapTwo .nodeCode (.refl _) k)))

def formCase (m d x : Term n) : Case m d x formClaim :=
  dispatch Sentence.valid .form Sentence.step Assembly.select openForm
    (fun _ _ => route 0 (node0 _ _ _) (route 1 (node1 _ _ _) (route 2 (node2 _ _ _)
      (route 3 (node3 _ _ _) (route 4 (node4 _ _ _) (route 5 (node5 _ _ _) reject)))))) x

def localStep : Local := fun {_} m d x {_} h =>
  .conjIntro (termCase m d x h) (.conjIntro (listCase m d x h) (formCase m d x h))

/-- When eliminating an existential and packing the fresh witness again,
the new variable occupies exactly the slot opened by the binder. -/
def repack (ok : Proof Δ (well w x)) :
    Proof Δ (.eq (instanceOf (.binary Shift.form x .one) fresh) x) := by
  have h := (run (Δ := Δ) localStep w .zero x).conjRight.conjRight.impElim
    ((mapTwo Sentence.valid (.refl x) (addZero w)).eqTrans ok)
  exact (Walk.Action.instanceEq _ _).eqTrans h

end TimeTravelZF.Arithmetic.Certificate.Recover
