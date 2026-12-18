import TimeTravelZF.BoundarySupplyKeep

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

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Preserve
open Travel.Agreement.ProofTree
open Prefix.Check (entries body project)
open Track.Batch (Directed)
variable {log ctx cs : Term n}

def paid (k : Nat) (p b : Term n) := snapshot k p (debit b)

def projectDebit (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (project k x (debit b)) (project k x b)) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    exact (Projection.hasDot (Frame.debitSlot hit)).eqTrans (Projection.hasDot hit).symmEq
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact (Projection.noDot (ordinaryNone _ lt)).eqTrans (Projection.noDot (ordinaryNone b lt)).symmEq

def debitDot (h : Proof Δ (Travel.slot (Travel.dots (snapshot k p b)) x a)) :
    Proof Δ (Travel.slot (Travel.dots (paid k p b)) x a) := by
  have ds := Prefix.Check.dotsEq (Δ := Δ) (archive k p) k b
  have hx := replaceBound (Projection.countOf ds) (.refl _) (Grid.inside h)
  have dt := Prefix.Check.dotsEq (Δ := Δ) (archive k p) k (debit b)
  have eq := (Projection.pointOf dt (chargedLive hx)).eqTrans ((projectDebit hx).eqTrans
    ((Projection.pointOf ds hx).symmEq.eqTrans (Inputs.value h)))
  have lt := replaceBound (Projection.countOf dt).symmEq (.refl _) (chargedLive hx)
  exact (Inputs.available lt).eqTrans (mapOne .succ eq)

def debitGraph (k : Nat) (p b : Term n) :
    Proof Δ (.eq (Travel.graph (paid k p b)) (Travel.graph (snapshot k p b))) := by
  have g : Proof Δ (.eq (parts (debit b)) (parts b)) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  exact mapOne .leftCode ((Prefix.Check.graphEq (archive k p) k (debit b)).eqTrans
    (g.eqTrans (Prefix.Check.graphEq (archive k p) k b).symmEq))

def debitDirected (k : Nat) (p b : Term n) : Directed (snapshot k p b) (paid k p b) where
  edge := by
    intro Γ x y h
    have eq := (Prefix.Check.countEq (Δ := Γ) (archive k p) k b).eqTrans
      ((Frame.debitWidth k b).symmEq.eqTrans (Prefix.Check.countEq (archive k p) k (debit b)).symmEq)
    exact .conjIntro (replaceBound eq (.refl _) (.conjLeft h))
      (.conjIntro (replaceBound eq (.refl _) (.conjLeft (.conjRight h)))
        (changeMem (debitGraph _ _ _) (.conjRight (.conjRight h))))

def debitLink (k : Nat) (N p b : Term n) :
    Inputs.Archive.Link N (snapshot k p b) (paid k p b) := by
  intro Γ y t j a d past v formula h
  have ar : Proof Γ (.eq (fst (paid k p b)) (fst (snapshot k p b))) :=
    (pairFields.left (archive k p) _).eqTrans (pairFields.left _ _).symmEq
  exact .conjIntro (Denials.rebase (.conjLeft h) debitDot debitDot
    (fun hit => (mapTwo Lists.lookup ar (.refl _)).eqTrans hit))
    (changeMem (debitGraph _ _ _) (.conjRight h))

theorem risePaid (k : Nat) (p b : Term n) :
    rise (paid k p b) = paid k (rise p) (rise b) := by
  unfold paid
  rw [riseSnapshot]
  simp only [rise,debit,chargedBody,Target.body,parts,companions,charge,pointer,controls,
    pair,Target.pair,fst,snd,Term.rename_binary,Term.rename_unary]

def pay (old : Proof Δ (Context.checks N q (snapshot k p b) log w ctx xs cs)) :
    Proof Δ (Context.checks N q (paid k p b) log w ctx xs cs) := by
  refine Move.keep ?_ ?_ ?_ old
  · rw [riseSnapshot,risePaid]
    exact debitLink _ _ _ _
  all_goals simp only [riseSnapshot,risePaid]; exact debitDirected _ _ _

end Preserve
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
