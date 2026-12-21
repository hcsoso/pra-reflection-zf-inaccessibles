import TimeTravelZF.CertificateJournalReopen

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.JournalExtension
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (freshOk up)
open Recover (fresh)
variable {n : Nat} {Δ : List (Formula n)} {w g m h p a e t : Term n}
set_option maxHeartbeats 1600000

open ClaimCode.Path (shiftEnv)
open Template (extendShift)

def allLines (m p a : Term n) := bind (line m p a)

def extendLaw (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t))
    (hm : Proof Δ (well (.unary .succ w) m)) (hh : Proof Δ (well (.unary .succ w) h))
    (hp : Proof Δ (well (.unary .succ w) p)) (ha : Proof Δ (well (.unary .succ w) a))
    (casesAt : ∀ {u : Term n}, Proof Δ (envOk (.unary .succ w) u) →
      Row Δ (.unary .succ w) u (fork h m (equals (up t) fresh))) :
    Row Δ w g (arrow (allLines m p a) (arrow (instanceOf a t) (allLines h p a))) := by
  have before := arrowOk hm (arrowOk hp ha)
  have after := arrowOk hh (arrowOk hp ha)
  have now := Instancing.preserves ha ht
  have c := extendEnv (allOk before) ctx
  have e := (extendShift (Δ := Δ) (instanceOf a t) (cons (allLines m p a) g)).eqTrans
    (mapTwo .nodeCode (.refl _) (extendShift _ _))
  have prior := Lifting.weaken (allOk before)
  have recent := Lifting.weaken now
  have v := extendEnv prior (shiftEnv ctx)
  have s := extendEnv recent v
  let old := reopen s before ⟨_,underPrefix (g := outerCtx g)
    [raisedGoal (instanceOf a t)] s prior⟩
  let last := transport s ha ht ⟨_,premise v recent⟩
  let child := force s hm hh hp ha (equalsOk (Instancing.shiftOk ht) (freshOk w))
    old (casesAt s) last
  have k := everyRow (extendEnv now c) after (child.context e.symmEq).check
  exact ⟨_,introArithmetic ctx (allOk before) (arrowOk now (allOk after))
    (introArithmetic c now (allOk after) k)⟩

end TimeTravelZF.Arithmetic.Certificate.JournalExtension
