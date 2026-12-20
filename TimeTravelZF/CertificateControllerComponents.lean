import TimeTravelZF.CertificateControllerBody

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Maximal (existsCode)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c : Term n}
variable {L : Language}

def denialAt (ctx : Proof Δ (envOk w (cons a (outerCtx (cons b (cons c g))))))
    (ok : Proof Δ (well w (raisedGoal c))) :
    Row Δ w (cons a (outerCtx (cons b (cons c g)))) (raisedGoal c) := by
  have e := (extendShift (Δ := Δ) b (cons c g)).eqTrans
    (mapTwo .nodeCode (.refl _) (extendShift c g))
  have j := mapTwo .nodeCode (.refl a) e
  have v := (mapTwo Context.valid j.symmEq (.refl _)).eqTrans ctx
  have h := underPrefix (g := outerCtx g) [a,raisedGoal b] v ok
  exact Row.context ⟨_,h⟩ j.symmEq

variable {d e f i j l : Term n}

def components (ctx : Proof Δ (envOk w g))
    (ha : Proof Δ (well w a)) (hb : Proof Δ (well w b)) (hc : Proof Δ (well w c))
    (hd : Proof Δ (well w d)) (he : Proof Δ (well w e)) (hf : Proof Δ (well w f))
    (hi : Proof Δ (well w i)) (hj : Proof Δ (well w j)) (hl : Proof Δ (well w l))
    (r : Row Δ w g (conj (conj a (conj b (conj c (conj d e)))) (conj (conj f (conj i j)) l))) :
    Row Δ w g a × Row Δ w g b × Row Δ w g c × Row Δ w g d × Row Δ w g e ×
      Row Δ w g f × Row Δ w g i × Row Δ w g j × Row Δ w g l := by
  have v := andOk hd he
  have u := andOk hc v
  have t := andOk hb u
  have y := andOk hi hj
  have z := andOk hf y
  let left := r.left ctx (andOk ha t)
  let right := r.right ctx (andOk z hl)
  let rest := left.right ctx t
  let arc := rest.right ctx u
  let pair := arc.right ctx v
  let file := right.left ctx z
  let log := file.right ctx y
  exact ⟨left.left ctx ha, rest.left ctx hb, arc.left ctx hc, pair.left ctx hd,
    pair.right ctx he, file.left ctx hf, log.left ctx hi, log.right ctx hj, right.right ctx hl⟩

end TimeTravelZF.Arithmetic.Certificate.Template
