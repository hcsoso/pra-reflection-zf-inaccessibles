import TimeTravelZF.CertificateSessionRestoreBalance

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w a b c d : Term n}

/-- At each address, a failed ordinary test returns a new entry to the
original log.  Apply the original universal assertion at that address. -/
def moveArchive (G : Ambient Δ w)
    (old : Proof Δ (well (.unary .succ w) a))
    (new : Proof Δ (well (.unary .succ w) b))
    (miss : Proof Δ (well (.unary .succ w) c))
    (answer : Proof Δ (well (.unary .succ w) d)) :
    Row Δ w (G.tail 0) (arrow (bind (arrow a (arrow c d)))
      (arrow (bind (arrow b (arrow c a))) (bind (arrow b (arrow c d))))) := by
  let A := arrow a (arrow c d)
  let B := arrow b (arrow c a)
  let C := arrow b (arrow c d)
  have ha := arrowOk old (arrowOk miss answer)
  have hb := arrowOk new (arrowOk miss old)
  have hc := arrowOk new (arrowOk miss answer)
  let F := G.push (allOk ha)
  let H := F.push (allOk hb)
  let K := H.up.push new
  let J := K.push miss
  have ctx := J.valid 0
  have ra : Row Δ (.unary .succ w) (J.tail 0) (raisedGoal (bind A)) :=
    ⟨_,underPrefix (g := G.up.tail 0) [c,b,raisedGoal (bind B)] ctx (Lifting.weaken (allOk ha))⟩
  have rb : Row Δ (.unary .succ w) (J.tail 0) (raisedGoal (bind B)) :=
    ⟨_,underPrefix (g := F.up.tail 0) [c,b] ctx (Lifting.weaken (allOk hb))⟩
  have entry := underPrefix (g := H.up.tail 0) [c] ctx new
  have denied := Assembly.premise (K.valid 0) miss
  have file := freshSpecialize ctx ha ra
  have back := freshSpecialize ctx hb rb
  have saved := applyRow ctx old (applyRow ctx (arrowOk miss old) back.check entry) denied
  have body := applyRow ctx answer (applyRow ctx (arrowOk miss answer) file.check saved) denied
  have proof : Row Δ (.unary .succ w) (H.up.tail 0) C :=
    ⟨_,introArithmetic (H.up.valid 0) new (arrowOk miss answer)
      (introArithmetic (K.valid 0) miss answer body)⟩
  have whole := everyRow (H.valid 0) hc (proof.context (H.shift 0).symmEq).check
  exact ⟨_,introArithmetic (G.valid 0) (allOk ha) (arrowOk (allOk hb) (allOk hc))
    (introArithmetic (F.valid 0) (allOk hb) (allOk hc) whole)⟩

end TimeTravelZF.Arithmetic.Certificate.Template