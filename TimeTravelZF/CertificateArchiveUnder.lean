import TimeTravelZF.CertificateSessionResultAccess

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly
variable {n : Nat} {Δ : List (Formula n)} {w g a b : Term n}

def Row.raiseLeft (ctx : Proof Δ (envOk (.unary .succ w) g)) (ok : Proof Δ (well w a))
    (h : Row Δ (.unary .succ w) g (raisedGoal (conj a b))) :
    Row Δ (.unary .succ w) g (raisedGoal a) :=
  (h.cast (Walk.Action.connective .shift 1 (by decide) (by decide) .zero a b)).left
    ctx (Lifting.weaken ok)

def Row.raiseRight (ctx : Proof Δ (envOk (.unary .succ w) g)) (ok : Proof Δ (well w b))
    (h : Row Δ (.unary .succ w) g (raisedGoal (conj a b))) :
    Row Δ (.unary .succ w) g (raisedGoal b) :=
  (h.cast (Walk.Action.connective .shift 1 (by decide) (by decide) .zero a b)).right
    ctx (Lifting.weaken ok)

end TimeTravelZF.Arithmetic.Certificate.Template

namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Template
open FamilyCode (ready grade moving inner)
variable (z : Fields) (k : Nat)
set_option maxHeartbeats 4000000

def archiveUnder (l : List (Term 2))
    (ctx : Proof hypotheses (envOk (.unary .succ (inner width))
      (prepend l ((z.opened k).up.tail 0)))) :
    let g := prepend l ((z.opened k).up.tail 0)
    Row hypotheses (.unary .succ (inner width)) g (raisedGoal (z.archive k)) ×
      Row hypotheses (.unary .succ (inner width)) g (raisedGoal (z.credit k)) := by
  let g := prepend l ((z.opened k).up.tail 0)
  have h : Row hypotheses (.unary .succ (inner width)) g (raisedGoal (z.contents k)) :=
    ⟨_, underPrefix (g := (z.withSaved k).outer.up.tail 0) l ctx (Lifting.weaken (z.contentsOk k))⟩
  have credit := andOk (z.creditOk k) (z.localOk k (moving k))
  have arc := andOk (z.archiveOk k) credit
  have front := h.raiseLeft ctx (z.frontOk k)
  have rest := front.raiseRight ctx (andOk (z.localOk k (grade k)) arc)
  have head := rest.raiseRight ctx arc
  exact ⟨head.raiseLeft ctx (z.archiveOk k), (head.raiseRight ctx credit).raiseLeft ctx (z.creditOk k)⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields