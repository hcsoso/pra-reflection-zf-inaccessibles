import TimeTravelZF.CertificateRecoverFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Maximal (existsCode)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c : Term n}

def shifted (G : Ambient Δ w) :
    Proof Δ (envOk (.unary .succ w) (outerCtx (G.tail 0))) :=
  (mapTwo Context.valid (G.shift 0) (.refl _)).eqTrans (G.valid 1)

def underExists (h : Proof Δ (well (.unary .succ w) a)) :
    Proof Δ (well (.unary .succ (.unary .succ w)) (.binary Shift.form a .one)) := by
  have e := Lifting.run (Δ := Δ) Lifting.localStep w .one a
  have u := (addSucc (Δ := Δ) w .zero).eqTrans (mapOne .succ (addZero w))
  have r := e.conjRight.conjRight.impElim ((mapTwo Sentence.valid (.refl _) u).eqTrans h)
  exact (mapTwo Sentence.valid (.refl _) (mapOne .succ u.symmEq)).eqTrans r

def reintroduce (ctx : Proof Δ (envOk (.unary .succ w) g))
    (ok : Proof Δ (well (.unary .succ w) b)) (body : Row Δ (.unary .succ w) g b) :
    Row Δ (.unary .succ w) g (raisedGoal (existsCode b)) := by
  have arg : Proof Δ (expression (.unary .succ w) Recover.fresh) :=
    variableOk (TreeScan.incBound (TreeScan.withinFromSub (zeroSub w)))
  let child := body.cast (Recover.repack ok).symmEq
  exact Row.cast ⟨_,packRow ctx (underExists ok) arg child.check⟩
    (Walk.Action.binder .shift 4 (by decide) .zero b).symmEq

/-- Keep the existential witness while changing the property verified at it. -/
def mapExists (G : Ambient Δ w) (ha : Proof Δ (well (.unary .succ w) a))
    (hb : Proof Δ (well (.unary .succ w) b)) (major : Row Δ w (G.tail 0) (existsCode a))
    (minor : Row Δ (.unary .succ w) (cons a (outerCtx (G.tail 0))) b) :
    Row Δ w (G.tail 0) (existsCode b) :=
  ⟨_,casesRow (G.valid 0) (exOk hb) major.check
    (reintroduce (extendEnv ha (shifted G)) hb minor).check⟩

def projectExists (G : Ambient Δ w) (ha : Proof Δ (well (.unary .succ w) a))
    (hb : Proof Δ (well (.unary .succ w) b))
    (major : Row Δ w (G.tail 0) (existsCode (conj a b))) :
    Row Δ w (G.tail 0) (existsCode b) :=
  mapExists G (andOk ha hb) hb major
    ⟨_,rightRow (extendEnv (andOk ha hb) (shifted G)) hb (premise (shifted G) (andOk ha hb))⟩

end TimeTravelZF.Arithmetic.Certificate.Template
