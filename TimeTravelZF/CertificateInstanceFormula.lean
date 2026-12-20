import TimeTravelZF.CertificateInstanceBinary

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Instancing
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (count)

open TreeScan.Travel (fst snd pair)
open Lifting (ensure flagLive)
open Lifting (open4 open5 openForm)

def node4 (m d x : Term n) : Case m d (cons (.numeral 4) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 4) x
  let w := origin m d
  let H := well w z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have q := depthAt (Δ := H :: Γ) Sentence.step z w
  have e := prior (MP.right (sourceAt Sentence.step z w))
    (unaryComp .succ _ (env Sentence.step z w) q) (WidthScan.deeper w (rightBound _ _))
  have child := e.symmEq.eqTrans (open4 ok)
  have r := (use (PRA.under H ih)
    (WidthScan.deeper d (rightBound (.numeral 4) x))).conjRight.conjRight
  have k := r.impElim ((mapTwo Sentence.valid (.refl _) (mapOne .succ (addSucc (fst m) d))).eqTrans child)
  exact .impIntro (Translation.moveWell (Walk.Action.binder (.inst (snd m)) 3 (by decide) d x)
    (allOk ((mapTwo Sentence.valid (.refl _) (addSucc (fst m) d).symmEq).eqTrans k)))

def node5 (m d x : Term n) : Case m d (cons (.numeral 5) x) formClaim := by
  intro Γ ih
  let z := cons (.numeral 5) x
  let w := origin m d
  let H := well w z
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  have q := depthAt (Δ := H :: Γ) Sentence.step z w
  have e := prior (MP.right (sourceAt Sentence.step z w))
    (unaryComp .succ _ (env Sentence.step z w) q) (WidthScan.deeper w (rightBound _ _))
  have child := e.symmEq.eqTrans (open5 ok)
  have r := (use (PRA.under H ih)
    (WidthScan.deeper d (rightBound (.numeral 5) x))).conjRight.conjRight
  have k := r.impElim ((mapTwo Sentence.valid (.refl _) (mapOne .succ (addSucc (fst m) d))).eqTrans child)
  exact .impIntro (Translation.moveWell (Walk.Action.binder (.inst (snd m)) 4 (by decide) d x)
    (exOk ((mapTwo Sentence.valid (.refl _) (addSucc (fst m) d).symmEq).eqTrans k)))

def formCase (m d x : Term n) : Case m d x formClaim :=
  dispatch Sentence.valid .form Sentence.step Assembly.select openForm
    (fun _ _ => route 0 (node0 _ _ _) (route 1 (node1 _ _ _) (route 2 (node2 _ _ _)
      (route 3 (node3 _ _ _) (route 4 (node4 _ _ _) (route 5 (node5 _ _ _) reject)))))) x

def localStep : Local := fun {_} m d x {_} h =>
  .conjIntro (termCase m d x h) (.conjIntro (listCase m d x h) (formCase m d x h))


def preserves {t : Term n} (ok : Proof Δ (well (.unary .succ w) x)) (arg : Proof Δ (expression w t)) :
    Proof Δ (well w (instanceOf x t)) := by
  let env := pair w t
  have l := pairFields.left (Γ := Δ) w t
  have r := pairFields.right (Γ := Δ) w t
  have h : Proof Δ (usable env) := (mapTwo Expression.valid r l).eqTrans arg
  have widthEq := (addZero (fst env)).eqTrans l
  have body := (run localStep env .zero x h).conjRight.conjRight.impElim
    ((mapTwo Sentence.valid (.refl x) (mapOne .succ widthEq)).eqTrans ok)
  have e := (Walk.Action.instanceEq (Δ := Δ) x t).eqTrans
    (mapThree (Substitution.scanWith Substitution.formulaStep) (.refl x) (.refl .zero) r.symmEq)
  exact (mapTwo Sentence.valid e widthEq.symmEq).eqTrans body

end TimeTravelZF.Arithmetic.Certificate.Instancing
