import TimeTravelZF.CertificateExchangeInstance

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.JournalExtension
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (freshOk up)
open Recover (fresh)
variable {n : Nat} {Δ : List (Formula n)} {w g m h p a e t : Term n}
set_option maxHeartbeats 1600000

def line (m p a : Term n) := arrow m (arrow p a)
def fork (h m e : Term n) := arrow h (arrow (Assembly.neg m) e)

def force (ctx : Proof Δ (envOk w g)) (hm : Proof Δ (well w m))
    (hh : Proof Δ (well w h)) (hp : Proof Δ (well w p))
    (ha : Proof Δ (well w a)) (he : Proof Δ (well w e))
    (old : Row Δ w g (line m p a)) (split : Row Δ w g (fork h m e))
    (last : Row Δ w g (arrow e a)) : Row Δ w g (line h p a) := by
  have l := arrowOk hm (arrowOk hp ha)
  have f := arrowOk hh (arrowOk (negOk hm) he)
  have r := arrowOk he ha
  have v := arrowOk hh (arrowOk hp ha)
  have c₁ := extendEnv l ctx
  have c₂ := extendEnv f c₁
  have c₃ := extendEnv r c₂
  have c₄ := extendEnv hh c₃
  have c₅ := extendEnv hp c₄
  have c₆ := extendEnv (negOk ha) c₅
  have c₇ := extendEnv hm c₆
  have readOld := underPrefix (g := g)
    [m,Assembly.neg a,p,h,arrow e a,fork h m e] c₇ l
  have guard := underPrefix (g := cons h (cons (arrow e a) (cons (fork h m e) (cons (line m p a) g))))
    [m,Assembly.neg a] c₇ hp
  have hit := applyRow c₇ ha (applyRow c₇ (arrowOk hp ha) readOld (premise c₆ hm)) guard
  have bad := applyRow c₇ (bottomOk w) (underPrefix [m] c₇ (negOk ha)) hit
  have miss := introArithmetic c₆ hm (bottomOk w) bad
  have test := underPrefix (g := cons (line m p a) g) [Assembly.neg a,p,h,arrow e a] c₆ f
  have found := applyRow c₆ he (applyRow c₆ (arrowOk (negOk hm) he) test
    (underPrefix [Assembly.neg a,p] c₆ hh)) miss
  have answered := applyRow c₆ ha (underPrefix [Assembly.neg a,p,h] c₆ r) found
  have got := applyRow c₅ ha (peirce c₅ ha) (introArithmetic c₅ (negOk ha) ha answered)
  have one := introArithmetic c₃ hh (arrowOk hp ha) (introArithmetic c₄ hp ha got)
  have law := introArithmetic ctx l (arrowOk f (arrowOk r v))
    (introArithmetic c₁ f (arrowOk r v) (introArithmetic c₂ r v one))
  exact ⟨_,applyRow ctx v (applyRow ctx (arrowOk r v)
    (applyRow ctx (arrowOk f (arrowOk r v)) law old.check) split.check) last.check⟩

end TimeTravelZF.Arithmetic.Certificate.JournalExtension
