import TimeTravelZF.CertificateJournalService

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (drop)
open Script.Scan (nonzeroTerm)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c t x y p l d e r : Term n}
variable {f : Program 1}
set_option maxHeartbeats 2000000


def compose (ctx : Proof Δ (envOk w g))
    (ha : Proof Δ (well w a)) (hb : Proof Δ (well w b)) (hc : Proof Δ (well w c))
    (bc : Row Δ w g (arrow b c)) (ab : Row Δ w g (arrow a b)) :
    Row Δ w g (arrow a c) := by
  have h₁ := arrowOk hb hc
  have h₂ := arrowOk ha hb
  have h₃ := arrowOk ha hc
  have u := extendEnv h₁ ctx
  have v := extendEnv h₂ u
  have z := extendEnv ha v
  have got := applyRow z hb (underPrefix (g := cons (arrow b c) g) [a] z h₂) (premise v ha)
  have fin := applyRow z hc (underPrefix (g := g) [a,arrow a b] z h₁) got
  have law := introArithmetic ctx h₁ (arrowOk h₂ h₃)
    (introArithmetic u h₂ h₃ (introArithmetic v ha hc fin))
  exact ⟨_,applyRow ctx h₃ (applyRow ctx (arrowOk h₂ h₃) law bc.check) ab.check⟩

def skip (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (well w a))
    (hb : Proof Δ (well w b)) : Row Δ w g (arrow b (arrow (Assembly.neg a) b)) := by
  have u := extendEnv hb ctx
  have v := extendEnv (negOk ha) u
  exact ⟨_,introArithmetic ctx hb (arrowOk (negOk ha) hb)
    (introArithmetic u (negOk ha) hb (underPrefix (g := g) [Assembly.neg a] v hb))⟩

def choose (ctx : Proof Δ (envOk w g)) (ha : Proof Δ (well w a))
    (hb : Proof Δ (well w b)) (got : Row Δ w g a) :
    Row Δ w g (arrow (Assembly.neg a) b) := by
  have u := extendEnv ha ctx
  have v := extendEnv (negOk ha) u
  have bad := applyRow v (bottomOk w) (premise u (negOk ha))
    (underPrefix (g := g) [Assembly.neg a] v ha)
  have law := introArithmetic ctx ha (arrowOk (negOk ha) hb)
    (introArithmetic u (negOk ha) hb (explode v hb bad))
  exact ⟨_,applyRow ctx (arrowOk (negOk ha) hb) law got.check⟩

def validLookup (safe : Safe f) (arg : Proof Δ (expression w t)) (x p : Term n) :
    Proof Δ (well w (lookup false f t x p)) :=
  atAddressOk false arg (allRows safe w x p)

def validChoice (safe : Safe f) (arg : Proof Δ (expression w t)) (x y p : Term n) :
    Proof Δ (well w (alternative false f t x y p)) :=
  atAddressOk false arg (andOk (equalsOk (keyOk w) (numeralOk _ _)) (selectOk safe w x))

def move (f : Program 1) (t p : Term n) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (lookup false f t x p) (lookup false f t y p)) :=
  Plan.addressMove false t (mapOne headP (mapTwo (fold keyCode f) h (.refl p)))

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
