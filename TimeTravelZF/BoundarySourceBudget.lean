import TimeTravelZF.BoundaryLaunchSentence
import TimeTravelZF.BoundaryBookSites
import TimeTravelZF.FundBranch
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

/-- Include the actual tower cut when computing the two allowances. -/
def program : Nat → Program 1
  | 0 => refutation 0
  | k+1 => refutationCut k

def tree (k : Nat) (p : Term n) := Term.unary (program k) p

def allowance (x : Term n) := Ordinary.budget (depth x) (demand x)

def fuel (k : Nat) : Program 1 := Inputs.Test.term (allowance (tree k (.var 0)))

theorem fuelSubst (k : Nat) (p : Term n) :
    (allowance (tree k (.var 0))).subst (Fin.cases p Fin.elim0) = allowance (tree k p) := by
  simp only [allowance,Ordinary.budget,Ordinary.bump,Ordinary.twice,depth,demand,summary,tree,
    fst,snd,Term.subst_binary,Term.subst_unary,Term.subst]
  all_goals rfl

def fuelEq (k : Nat) (p : Term n) :
    Proof Δ (.eq (.unary (fuel k) p) (allowance (tree k p))) := by
  rw [← fuelSubst]
  exact Inputs.Test.termEq (Fin.cases p Fin.elim0) _

def input (k : Nat) (p : Term n) := root k (.unary (fuel k) p) p

def funds (N b x : Term n) :=
  Formula.conj (Ordinary.entry b (depth x)) (Internal.lower N (demand x))

def startFunds (k : Nat) (driver : Program 3) (p : Term n) :
    let g := input k p
    Proof Δ (funds (header g).budget (here k driver g .zero).board (tree k p)) := by
  let c := Term.unary (fuel k) p
  let x := tree k p
  have F := readRoot (Δ := Δ) k c p
  have eq := fuelEq (Δ := Δ) k p
  have paid := F.fuel.eqTrans eq
  have localCost : Proof Δ (Internal.lower (Ordinary.bump 5 (.unary .succ (fuel0 (input k p))))
      (allowance x)) := by
    iterate 6 apply withinNext
    exact replaceBound paid.symmEq (.refl _) (withinSelf _)
  have all := replaceBound eq.symmEq (.refl _) (Ordinary.grade (depth x) (demand x))
  exact .conjIntro (Ordinary.startEntry (a := demand x) k driver F.pin localCost)
    (replaceBound F.budget.symmEq (.refl _) (withinNext (withinNext (withinNext all))))

def sourceReady (k : Nat) (p : Term n) : Formula n :=
  match k with
  | 0 => certified (tree 0 p) .zero
  | j+1 => TowerReplay.ready j (tree (j+1) p) (Theory.Compile.base j) .zero

def prepare (proof : Proof Δ (certified (.unary (refutation k) p) (gamma k))) :
    Proof Δ (sourceReady k p) := by
  cases k with
  | zero => exact proof
  | succ k =>
    let xs : Fin 1 → Term n := Fin.cases p Fin.elim0
    have A : Proof Δ (.eq (.app (assP 1 k) xs) (asserted k)) := constPAt _ xs
    have G := baseAt (Δ := Δ) k xs
    have U := binaryComp .nodeCode _ _ xs A (Proof.equation (.zero xs))
    have L : Proof Δ (.eq (.app (refutation (k+1)) xs) (.unary (refutation (k+1)) p)) := .refl _
    have left := Theory.Compile.move (.refl _) (positiveGamma k).symmEq proof
    exact TowerReplay.prepared (joinAt G (keepAt U (binaryComp .nodeCode _ _ xs A G) L)
      (rightAt k xs) (includeOne (presentHead _ _) (Theory.Compile.preserve k left)) (bookValid k))

def initial (k : Nat) (driver : Program 3) (p : Term n) :=
  let g := input k p
  Formula.conj (sourceReady k p)
    (.conj (funds (header g).budget (here k driver g .zero).board (tree k p))
      (.conj (current k (compile k driver) g .zero) (Identity.atRow k (compile k driver) g .zero)))

def start (driver : Program 3)
    (proof : Proof Δ (certified (.unary (refutation k) p) (gamma k))) :
    Proof Δ (initial k driver p) :=
  .conjIntro (prepare proof) (.conjIntro (startFunds _ _ _) (Launch.begin _ _ _ _))

def startInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.imp (.eq (.unary (Theory.refute k) (.var 0)) .one) (initial k driver (.var 0)))) :=
  .allIntro (.impIntro (start driver (refutationValid k assumeEq)))

end SourceBudget
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
