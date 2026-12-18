import TimeTravelZF.BoundarySourceProgress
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

namespace SourceBudget
open Theory.Compile
open Travel.Funding (depth demand required)
open Travel.Placement (summary)
open Lowering


def leading (rest : Program 3) := Program.ifZero.apply₃ (.proj 0) Ordinary.tick rest

def firstCommand (rest : Program 3) (v g : Term n) :
    Proof Δ (.eq (.ternary (leading rest) .zero v g) (askDraw (roof .zero))) := by
  let ys := triple .zero v g
  exact (ternaryComp .ifZero (.proj 0) Ordinary.tick rest ys (.equation (.proj 0 ys))
    (Ordinary.tickEq .zero v g) (.refl _)).eqTrans (zeroBranch _ _)

def laterCommand (rest : Program 3) (i v g : Term n) :
    Proof Δ (.eq (.ternary (leading rest) (.unary .succ i) v g)
      (.ternary rest (.unary .succ i) v g)) := by
  let ys := triple (.unary .succ i) v g
  exact (ternaryComp .ifZero (.proj 0) Ordinary.tick rest ys (.equation (.proj 0 ys))
    (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def step (k : Nat) (rest : Program 3) (p : Term n) :
    Proof Δ (progress k (leading rest) (input k p) .zero) :=
  pay (.conjLeft (Launch.begin k (compile k (leading rest)) _ _))
    (firstCommand rest _ _) (.conjLeft (startFunds k (leading rest) p))

def firstCheck (k : Nat) (rest : Program 3) (p : Term n) :
    Proof Δ (Inputs.passes (checkCode k (compile k (leading rest))) .one (input k p)) :=
  (Inputs.yes (giveGuard (.conjLeft (step k rest p)))).eqTrans (Inputs.empty _ _)

def firstPlay (k : Nat) (rest : Program 3) (p : Term n) :
    Proof Δ ((reduction k (compile k (leading rest)) (fuel k)).legalAt p (amount .one)) :=
  legalFrom (atRoot (firstCheck k rest p))

def saved (k : Nat) (g : Term n) (row : Row n) :=
  let cfg := header g
  Formula.conj (Travel.slot row.log (time k cfg.budget cfg.archive cfg.base cfg.height 3) (page k g))
    (mem (companions row.board) (pair row.key row.marker))

def linked (k : Nat) (rest : Program 3) (p : Term n) :
    let g := input k p
    let row := here k (leading rest) g .one
    Proof Δ (.conj (saved k g row) (Identity.board k row.log (page k g))) := by
  let g := input k p
  let row := here k (leading rest) g .one
  have now := Proof.conjLeft (Proof.conjRight (step (Δ := Δ) k rest p))
  have reserve := Reserve.unpack (.conjRight now)
  have valid := Identity.checked (validRoot k _ _) (firstCheck (Δ := Δ) k rest p)
  exact .conjIntro (.conjIntro reserve.past reserve.mark)
    (Identity.page (.conjRight valid) reserve.past)

/-- A branch certificate concerns syntax, controls and the physical
reserve. Logical values of the context are a separate obligation. -/
def split (k : Nat) (rest : Program 3) (p : Term n) :=
  let g := input (k+1) p
  let N := (header g).budget
  let row := here (k+1) (leading rest) g .one
  Formula.conj (saved (k+1) g row)
    (.conj (Identity.board (k+1) row.log (page (k+1) g))
    (.conj (Internal.lower row.amount (required (asserted k)))
    (.conj (TowerReplay.ready k (leftTree k p) (TreeScan.push (asserted k) (Theory.Compile.base k)) .zero)
    (.conj (funds N (page (k+1) g) (leftTree k p))
    (.conj (TowerReplay.ready k (bookRoot k) (bookContext k) .zero)
      (funds N row.board (bookRoot k)))))))

def splitProof (rest : Program 3)
    (proof : Proof Δ (certified (.unary (refutation (k+1)) p) (gamma (k+1)))) :
    Proof Δ (split k rest p) := by
  let g := input (k+1) p
  have left := Theory.Compile.move (.refl _) (positiveGamma k).symmEq proof
  have weakening := includeOne (presentHead (asserted k) (Theory.Compile.base k))
    (Theory.Compile.preserve k left)
  have ok := startFunds (Δ := Δ) (k+1) (leading rest) p
  have bounds := towerBounds k p (.conjRight ok)
  have spentNow := Proof.conjRight (.conjRight (step (Δ := Δ) (k+1) rest p))
  have credit := (Proof.conjRight spentNow).eqTrans (seedCredit _ _ _)
  have reserve := linked (Δ := Δ) (k+1) rest p
  have stored := savedChild ok (.conjLeft (.conjRight (.conjRight bounds)))
    (savedControls _ _ _)
  have live := liveChild ok (.conjLeft (.conjRight bounds)) (.conjLeft spentNow)
  exact .conjIntro (.conjLeft reserve) (.conjIntro (.conjRight reserve)
    (.conjIntro (replaceBound credit.symmEq (.refl _) (.conjLeft bounds))
    (.conjIntro (TowerReplay.prepared weakening) (.conjIntro stored
      (.conjIntro (TowerReplay.prepared (bookValid k)) live)))))

def splitInPRA (k : Nat) (rest : Program 3) : Proof (n := 0) []
    (.all (.imp (.eq (.unary (Theory.refute (k+1)) (.var 0)) .one)
      (split k rest (.var 0)))) :=
  .allIntro (.impIntro (splitProof rest (refutationValid _ assumeEq)))

end SourceBudget
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
