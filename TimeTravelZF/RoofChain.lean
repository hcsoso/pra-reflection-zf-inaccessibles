import TimeTravelZF.RoofPin

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

variable {k m : Term n}

def unpinned (y : Term n) (e : Proof Δ (.eq (pin s) .zero)) :
    Proof Δ (pinGuard s y (pin s)) :=
  .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ e)))

/-- Starting a new budget cycle or using another unit of the
existing one. In the latter case a nonempty pin needs an old edge
only if the amount will drop to one. -/
inductive Clearance (Δ : List (Formula n)) (N s x y : Term n) where
  | restart : Proof Δ (.eq (amount s) .one) →
      Proof Δ (Internal.lower N (.unary .succ .one)) → Clearance Δ N s x y
  | descend : Proof Δ (.eq (amount s) .one) →
      Proof Δ (Internal.lower N .one) → Proof Δ (boundedEdge s y x) → Clearance Δ N s x y
  | spare : Proof Δ (Internal.lower (amount s) (.unary .succ (.unary .succ .one))) →
      Clearance Δ N s x y
  | lastUnit : Proof Δ (Internal.lower (amount s) (.unary .succ .one)) →
      Proof Δ (pinGuard s y (pin s)) → Clearance Δ N s x y

def Clearance.nextDraw (c : Clearance Δ N s x y) (pos : Proof Δ (nonzeroTerm k))
    (base : Proof Δ (Internal.lower (count s) (.unary .succ y))) :
    DrawReady Δ (output N s x k) y := by
  cases c with
  | restart one room => exact afterReset x pos base one room
  | descend one room e => exact pinnedReset pos one room e
  | spare room => exact afterDecrement N x pos base room
  | lastUnit room ok => exact pinnedDecrement N x pos base room ok

def chain (k frame deps arg : Term n) (first : DrawReady Δ s x)
    (budget : Proof Δ (Internal.lower N .one)) (pos : Proof Δ (nonzeroTerm m))
    (base : Proof Δ (Internal.lower (count s) (.unary .succ y))) (c : Clearance Δ N s x y) :
    let p := prior N s x k
    let dst := output N (post N s x k) y m
    let cmd := call dst (denial (count p) (.unary .succ (count p)) frame deps) arg
    let moves := push (action y m) (tape x (lengthTwo k))
    Proof Δ (.conj
      (.eq (.ternary Batch.runBlock N (.unary .succ s) (.binary Batch.extend moves (fst cmd)))
        (.unary .succ (result dst (fresh N p) (mark N p) (snd (roof N p)) (fresh N p)
          (count p) (.unary .succ (count p)))))
      (.eq (snd cmd) (restored frame deps arg (count p)))) :=
  continueWith frame deps arg (drawBlock (k := lengthTwo k) N first (.succNotZero _))
    (drawReserve N s x k) budget (c.nextDraw (.succNotZero _) base) pos

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
