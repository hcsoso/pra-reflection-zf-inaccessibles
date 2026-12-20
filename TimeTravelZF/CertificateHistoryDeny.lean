import TimeTravelZF.CertificateRecoverHistory

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Maximal (existsCode)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c : Term n}
variable {L : Language}

def freshSpecialize (ctx : Proof Δ (envOk (.unary .succ w) g))
    (ok : Proof Δ (well (.unary .succ w) a))
    (h : Row Δ (.unary .succ w) g (raisedGoal (bind a))) :
    Row Δ (.unary .succ w) g a := by
  have arg : Proof Δ (expression (.unary .succ w) Recover.fresh) :=
    variableOk (TreeScan.incBound (TreeScan.withinFromSub (zeroSub w)))
  let child := h.cast (Walk.Action.binder .shift 3 (by decide) .zero a)
  have e := Recover.repack ok
  exact Row.cast ⟨_,specializeRow ctx (Translation.moveWell e ok) arg child.check⟩ e

/-- The witness of the first assumption refutes a universal denial.
The deduction uses only the arithmetic leaf checker. -/
def contradictAll (G : Ambient Δ w) (ok : Proof Δ (well (.unary .succ w) a)) :
    Row Δ w (cons (existsCode a) (G.tail 0)) (Assembly.neg (bind (Assembly.neg a))) := by
  have u := exOk ok
  have v := allOk (negOk ok)
  let B := (G.push u).push v
  have ctx := B.valid 0
  have major := underPrefix (g := G.tail 0) [bind (Assembly.neg a)] ctx u
  have raised := shifted B
  have ext := extendEnv ok raised
  have e := extendShift (Δ := Δ) (bind (Assembly.neg a)) (cons (existsCode a) (G.tail 0))
  let y := outerCtx (cons (existsCode a) (G.tail 0))
  have j := mapTwo .nodeCode (Proof.refl (Δ := Δ) a) e
  have side := (mapTwo Context.valid j.symmEq (.refl _)).eqTrans ext
  have atOne := underPrefix (g := y) [a] side (Lifting.weaken v)
  let all : Row Δ (.unary .succ w) (cons a (outerCtx (B.tail 0)))
      (raisedGoal (bind (Assembly.neg a))) :=
    Row.context ⟨_,atOne⟩ j.symmEq
  have no := freshSpecialize ext (negOk ok) all
  have bad := applyRow ext (bottomOk _) no.check (premise raised ok)
  let r : Row Δ (.unary .succ w) (cons a (outerCtx (B.tail 0))) bottom := ⟨_,bad⟩
  have result := casesRow ctx (bottomOk w) major (r.cast (Walk.Action.falsum .shift .zero).symmEq).check
  exact ⟨_,introArithmetic (extendEnv u (G.valid 0)) v (bottomOk _) result⟩

def HistoryRow.denyExists (G : Ambient Δ w) (ok : Proof Δ (well (.unary .succ w) a))
    (bad : HistoryRow L Δ (.unary .succ w)
      (cons a (outerCtx (cons (existsCode a) (G.tail 0)))) bottom) :
    HistoryRow L Δ w (G.tail 0) (Assembly.neg (existsCode a)) :=
  (((contradictAll G ok).history L).apply
    (HistoryRow.general (extendEnv (exOk ok) (G.valid 0)) bad.discharge)).discharge

end TimeTravelZF.Arithmetic.Certificate.Template
