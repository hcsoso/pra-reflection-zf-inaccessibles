import TimeTravelZF.BoundaryBankFacts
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

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

open Travel.Agreement.ProofTree.Depth.Ledger (bank)

def pad (L : Term n) : Nat → Term n
  | 0 => L
  | h+1 => savedPage (pad L h) .zero

def aligned (L p : Term n) :=
  Formula.conj (.eq (size p) (size L)) (Travel.slot L two bank)

def align (k : Nat) (c a : Term n) :
    Proof Δ (aligned labels (header (root k c a)).archive) :=
  .conjIntro ((mapOne Lists.size (readRoot _ _ _).log).eqTrans (logSize _ _)) tagged

def push (ok : Proof Δ (aligned L p)) (b m : Term n) :
    Proof Δ (aligned (savedPage L m) (savedPage p b)) :=
  .conjIntro ((Target.appendSize _ _).eqTrans ((mapOne .succ (.conjLeft ok)).eqTrans
    (Target.appendSize _ _).symmEq)) (Travel.Birth.old (cell m .zero) (.conjRight ok))

def rewrite (eq : Proof Δ (.eq s p)) (ok : Proof Δ (aligned L p)) : Proof Δ (aligned L s) :=
  .conjIntro ((mapOne Lists.size eq).eqTrans (.conjLeft ok)) (.conjRight ok)

def alignSeries (k : Nat) (M b i : Term n) (h : Nat) (ok : Proof Δ (aligned L p)) :
    Proof Δ (aligned (pad L h) (Series.logAt k M p b i h)) := by
  induction h with
  | zero => exact ok
  | succ h ih => exact push ih _ _

def alignStage (k : Nat) (c a : Term n) (h : Nat) :
    let cfg := header (root k c a)
    Proof Δ (aligned (pad labels h) (Series.logAt k cfg.budget cfg.archive cfg.base cfg.height h)) :=
  alignSeries _ _ _ _ h (align _ _ _)

def alignSeed (k : Nat) (driver : Program 3) (c a : Term n) :
    Proof Δ (aligned (pad labels 4) (here k driver (root k c a) .zero).log) := by
  have eq := (zeroEq (Δ := Δ) k (compile k driver) (root k c a)).eqTrans (seedEq _ _ _)
  exact rewrite (leftField (leftField (leftField eq))) (alignStage k c a 4)

def alignLive (k : Nat) (rest : Program 3) (p : Term n) :
    Proof Δ (aligned (pad labels 5)
      (here k (SourceBudget.leading rest) (SourceBudget.input k p) .one).log) := by
  let driver := SourceBudget.leading rest
  let g := SourceBudget.input k p
  let b := (here k driver g .zero).board
  have pos := Ordinary.live (Proof.conjLeft (SourceBudget.startFunds (Δ := Δ) k driver p))
  have plan := roofPlan (k := k) (Δ := Δ) (Command.debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have cmd : Proof Δ (.eq (inputAt k driver g .zero) (askDraw (Permanent.roof .zero))) :=
    SourceBudget.firstCommand rest _ _
  have out := Command.draw (.conjLeft (Launch.begin _ _ _ _)) cmd (Frame.paid pos) plan
  have eq := Proof.conjLeft (.conjRight (.conjRight (.conjRight out)))
  exact rewrite eq (push (alignSeed k driver _ p) _ _)

def alignPair (ok : Proof Δ (aligned L (here k driver g i).log))
    (move : Proof Δ (ChoiceBatch.switched k driver g i a)) :
    Proof Δ (aligned (pad L 2) (here k driver g (.unary .succ i)).log) :=
  rewrite (.conjLeft (.conjRight (.conjRight (.conjRight move)))) (alignSeries _ _ _ _ 2 ok)

def alignTrip (ok : Proof Δ (aligned L (here k driver g i).log))
    (move : Proof Δ (Regularity.afterTrip k driver g i x y s r a d u v H)) :
    Proof Δ (aligned L (here k driver g (.unary .succ i)).log) :=
  rewrite (.conjLeft (.conjRight (.conjRight move))) ok

end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
