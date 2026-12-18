import TimeTravelZF.BoundaryChoiceKeep
import TimeTravelZF.BoundarySourceChoice
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace ChoiceBatch
variable {driver : Program 3}

variable {V X Y Z P T : Term n}


def reserveLink (ok : Proof Δ (current k (compile k driver) g i)) :
    let cfg := header g
    let now := here k driver g i
    let j := Series.handle k cfg.budget cfg.archive cfg.base cfg.height 2
    let u := Series.body k cfg.budget cfg.archive cfg.base cfg.height 3
    Proof Δ (active k driver g i now.key now.marker u j cfg.height
      (time k cfg.budget cfg.archive cfg.base cfg.height 2)
      (time k cfg.budget cfg.archive cfg.base cfg.height 3) now.amount now.first now.second) := by
  let cfg := header g
  let now := here k driver g i
  let j := Series.handle k cfg.budget cfg.archive cfg.base cfg.height 2
  let u := Series.body k cfg.budget cfg.archive cfg.base cfg.height 3
  have v := Reserve.unpack (.conjRight ok)
  have link : Link Δ k cfg.budget now.log now.board now.key now.marker u j cfg.height
      (time k cfg.budget cfg.archive cfg.base cfg.height 2)
      (time k cfg.budget cfg.archive cfg.base cfg.height 3) now.amount now.first now.second :=
    ⟨v.mark,v.key,v.marker,v.past,Series.ordinaryAt (l := 2) (h := 3)
      k cfg.budget cfg.archive cfg.base cfg.height (by decide),v.seen,v.hj,v.selfLink⟩
  exact link.give

def request (k : Nat) (driver : Program 3) (g i H : Term n) :=
  let cfg := header g
  let now := here k driver g i
  let j := Series.handle k cfg.budget cfg.archive cfg.base cfg.height 2
  askTrip now.key now.marker now.marker j H

def resumed (k : Nat) (driver : Program 3) (g i H : Term n) :=
  let cfg := header g
  let now := here k driver g i
  let j := Series.handle k cfg.budget cfg.archive cfg.base cfg.height 2
  let u := Series.body k cfg.budget cfg.archive cfg.base cfg.height 3
  returnedAt k driver g i now.key now.marker u j cfg.height
    (time k cfg.budget cfg.archive cfg.base cfg.height 2)
    (time k cfg.budget cfg.archive cfg.base cfg.height 3) now.amount now.first now.second H

def returnReserve (ok : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (request k driver g i H)))
    (credit : Proof Δ (Internal.lower (here k driver g i).amount (.unary .succ H)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade H)) :
    Proof Δ (resumed k driver g i H) :=
  call ok cmd (reserveLink ok) credit le

open Launch.SourceBudget (leading)

/-- Before the first return both reserve registers still contain the
original budget. No comparison of later formula grades is assumed. -/
def untapped (k : Nat) (rest : Program 3) (p : Term n) :
    let row := here k (leading rest) (Launch.SourceBudget.input k p) .one
    Proof Δ (.eq row.grade row.amount) := by
  let g := Launch.SourceBudget.input k p
  let driver := leading rest
  let pol := compile k driver
  let b := (here k driver g .zero).board
  have seed := (zeroEq (Δ := Δ) k pol g).eqTrans (seedEq _ _ _)
  have grade := leftField (rightField (rightField (rightField seed)))
  have pos := Ordinary.live (Proof.conjLeft (Launch.SourceBudget.startFunds (Δ := Δ) k driver p))
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have cmd : Proof Δ (.eq (inputAt k driver g .zero) (askDraw (roof .zero))) :=
    Launch.SourceBudget.firstCommand rest _ _
  have out := (emitDraw k cmd).eqTrans (drawEq (Frame.paid pos) plan)
  have written := Generate.first ((nextEq (Δ := Δ) k pol g .zero).eqTrans (updateEq _ _ _ _))
    (leftField out) (leftField (rightField out))
  have unchanged := leftField (rightField (rightField (rightField written)))
  have step := Launch.SourceBudget.step (Δ := Δ) k rest p
  have amount := (Proof.conjRight (.conjRight (.conjRight step))).eqTrans
    (Launch.SourceBudget.seedCredit _ _ _)
  exact unchanged.eqTrans (grade.eqTrans amount.symmEq)

def rootReturn (rest : Program 3)
    (proof : Proof Δ (.eq (.unary (Theory.refute (k+1)) p) .one))
    (cmd : Proof Δ (.eq (inputAt (k+1) (leading rest) (Launch.SourceBudget.input (k+1) p) .one)
      (request (k+1) (leading rest) (Launch.SourceBudget.input (k+1) p) .one
        (.unary Aux.Replay.Numeric.gradeCode (Theory.Compile.asserted k)))))
 :
    Proof Δ (resumed (k+1) (leading rest) (Launch.SourceBudget.input (k+1) p) .one
      (.unary Aux.Replay.Numeric.gradeCode (Theory.Compile.asserted k))) := by
  have split := Launch.SourceBudget.splitProof rest (Theory.Compile.refutationValid _ proof)
  have live := Launch.SourceBudget.step (Δ := Δ) (k+1) rest p
  have credit := Proof.conjLeft (.conjRight (.conjRight split))
  exact returnReserve (.conjLeft (.conjRight live)) cmd credit
    (replaceBound (untapped (k+1) rest p).symmEq (.refl _) (withinPrev credit))

end ChoiceBatch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
