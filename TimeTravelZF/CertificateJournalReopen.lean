import TimeTravelZF.CertificateJournalForce

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.JournalExtension
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (freshOk up)
open Recover (fresh)
variable {n : Nat} {Δ : List (Formula n)} {w g m h p a e t : Term n}
set_option maxHeartbeats 1600000

def reopen (ctx : Proof Δ (envOk (.unary .succ w) g))
    (ok : Proof Δ (well (.unary .succ w) a))
    (prev : Row Δ (.unary .succ w) g (raisedGoal (bind a))) :
    Row Δ (.unary .succ w) g a := by
  have r := prev.cast (Walk.Action.binder .shift 3 (by decide) .zero a)
  have e := Recover.repack ok
  exact Row.cast ⟨_,specializeRow ctx (Translation.moveWell e ok) (freshOk w) r.check⟩ e

def transport (ctx : Proof Δ (envOk (.unary .succ w) g))
    (ha : Proof Δ (well (.unary .succ w) a)) (ht : Proof Δ (expression w t))
    (saved : Row Δ (.unary .succ w) g (raisedGoal (instanceOf a t))) :
    Row Δ (.unary .succ w) g (arrow (equals (up t) fresh) a) := by
  have e := Recover.repack ha
  have u := Template.underExists ha
  have x := Instancing.preserves u (Instancing.shiftOk ht)
  have v := equalsOk (Instancing.shiftOk ht) (freshOk w)
  have c := extendEnv x ctx
  have s := extendEnv v c
  have r := replaceRow s u (Translation.moveWell e ha) (premise c v)
    (underPrefix (g := g) [equals (up t) fresh] s x)
  have q := (Row.cast ⟨_,r⟩ e).check
  have law := introArithmetic ctx x (arrowOk v ha) (introArithmetic c v ha q)
  exact ⟨_,applyRow ctx (arrowOk v ha) law (saved.cast (Exchange.commute ha ht)).check⟩

end TimeTravelZF.Arithmetic.Certificate.JournalExtension
