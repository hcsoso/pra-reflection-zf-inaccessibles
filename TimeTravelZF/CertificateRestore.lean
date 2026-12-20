import TimeTravelZF.CertificateClassical
import TimeTravelZF.CheckCompile

/-! Turn a refutation of the negated conclusion into a certificate
of the conclusion, uniformly in the surrounding numerical sequent. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w g a p : Term n}

def restoreCode (w g a p : Term n) :=
  let h := cons (neg a) g
  let z := absurdCode w (cons bottom h) a (firstCode w h bottom)
  let d := embedCode (row w h (arrow bottom a) 1 z) w h (arrow bottom a)
  let c := embedCode (peirceCode w g a) w g (peirceForm a)
  MP.code (arrow (neg a) a) c (introCode (MP.code bottom d p))

def restore (L : HistoryInduction.Language) (ctx : Proof Δ (envOk w g))
    (ok : Proof Δ (well w a)) (bad : Proof Δ ((rules L).ok p w (cons (neg a) g) bottom)) :
    Proof Δ ((rules L).ok (restoreCode w g a p) w g a) := by
  have extended := extendEnv (negOk ok) ctx
  have falsity := bottomOk (Δ := Δ) w
  have h := explode (extendEnv falsity extended) ok (premise extended falsity)
  have d := embed L (introArithmetic extended falsity ok h)
  have r := MP.execute (rules L).last d bad
  have c := introduce (MP.dispatch (rules L).last) r
  exact MP.execute (rules L).last (embed L (peirce ctx ok)) c

end TimeTravelZF.Arithmetic.Certificate.Assembly