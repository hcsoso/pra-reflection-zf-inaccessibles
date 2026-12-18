import TimeTravelZF.BoundarySupplyLeaf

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

def projectOld (M p c i f e : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (.eq (project k x (afterBirth k M p b c (tag i f e))) (project k x b)) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    exact (Projection.hasDot (Frame.birthSlot M p c i f e hit)).eqTrans (Projection.hasDot hit).symmEq
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact (Projection.noDot (ordinaryNone _ lt)).eqTrans (Projection.noDot (ordinaryNone b lt)).symmEq

def current (k : Nat) (M p b c i f e : Term n) :=
  snapshot k (savedPage p b) (afterBirth k M p b c (tag i f e))

def live (M p c i f e : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (inBoard k (afterBirth k M p b c (tag i f e)) x) :=
  replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinNext hx)

def dotSlot (M c i f e : Term n) (h : Proof Δ (Travel.slot (Travel.dots (snapshot k p b)) x a)) :
    Proof Δ (Travel.slot (Travel.dots (current k M p b c i f e)) x a) := by
  have ds := Prefix.Check.dotsEq (Δ := Δ) (archive k p) k b
  have hx := replaceBound (Projection.countOf ds) (.refl _) (Grid.inside h)
  have hy := live M p c i f e hx
  have dt := Prefix.Check.dotsEq (Δ := Δ) (archive k (savedPage p b)) k
    (afterBirth k M p b c (tag i f e))
  have eq := (Projection.pointOf dt hy).eqTrans ((projectOld M p c i f e hx).eqTrans
    ((Projection.pointOf ds hx).symmEq.eqTrans (Inputs.value h)))
  have lt := replaceBound (Projection.countOf dt).symmEq (.refl _) hy
  exact (Inputs.available lt).eqTrans (mapOne .succ eq)

def oldPage (B : Term n) (h : Proof Δ (Travel.slot (fst (snapshot k p b)) x a)) :
    Proof Δ (Travel.slot (fst (snapshot k (savedPage p b) B)) x a) := by
  have lt := replaceBound (pageSize k p b) (.refl _) (Grid.inside h)
  have hit := Inputs.available (g := p) (i := x) lt
  have eq := (Inputs.value (pageSlot k b hit)).symmEq.eqTrans (Inputs.value h)
  exact (pageSlot k B (Travel.Birth.old (cell b .zero) hit)).eqTrans (mapOne .succ eq)

def directed (k : Nat) (M p b c i f e : Term n) :
    Directed (snapshot k p b) (current k M p b c i f e) where
  edge := by
    intro Γ x y h
    let spec := tag i f e
    let dst := enlarged k M p b c spec
    let ar := archive k (savedPage p b)
    let ys := triple M (pair p b) (pair c spec)
    have st : Proof Γ (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
    have src : Proof Γ (.eq (Permanent.glue M p b c spec) (fst (parts b))) :=
      mapOne .leftCode (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys (Target.right st)))
    have len := Prefix.Check.countEq (Δ := Γ) (archive k p) k b
    have pos := (newWidth (Δ := Γ) k M p b c i f e).symmEq
    have hx := replaceBound pos (.refl _) (withinNext (replaceBound len (.refl _) (Proof.conjLeft h)))
    have hy := replaceBound pos (.refl _) (withinNext (replaceBound len (.refl _) (Proof.conjLeft (Proof.conjRight h))))
    have g := (leftField (rightField (afterEq (Δ := Γ) k M p b c i f e))).eqTrans
      (Permanent.closeEq _ _ _ _)
    have out := (Prefix.Check.countEq (Δ := Γ) ar k (afterBirth k M p b c spec)).eqTrans
      ((widthAfter _ _ _ _ _ _ _ _).eqTrans pos)
    have edge := changeMem (src.eqTrans (mapOne .leftCode
      (Prefix.Check.graphEq (archive k p) k b)).symmEq) (Proof.conjRight (Proof.conjRight h))
    exact .conjIntro (replaceBound out.symmEq (.refl _) hx) (.conjIntro
      (replaceBound out.symmEq (.refl _) hy) (changeMem
        (mapOne .leftCode ((Prefix.Check.graphEq ar _ _).eqTrans g))
        (satSingle _ hx hy (Travel.Agreement.direct edge))))

def keepLive (k : Nat) (N M p b c i f e : Term n) :
    Inputs.Archive.Link N (snapshot k p b) (current k M p b c i f e) := by
  intro Γ y t j a d past v formula h
  have old := Proof.conjLeft h
  have hy := Grid.inside (Proof.conjLeft old)
  have refl := (directed k M p b c i f e).edge (i := y) (j := y)
    (Γ := Γ) (.conjIntro hy (.conjIntro hy (.conjRight h)))
  exact .conjIntro (Denials.rebase old (dotSlot M c i f e) (dotSlot M c i f e) (oldPage _))
    (.conjRight (.conjRight refl))

theorem riseSnapshot (k : Nat) (p b : Term n) :
    rise (snapshot k p b) = snapshot k (rise p) (rise b) := by
  simp only [snapshot,archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,
    mapped,indices,width,parts,controls,pair,fst,snd,rise,Term.rename_binary,Term.rename_unary,Term.rename_zero]

theorem riseCurrent (k : Nat) (M p b c i f e : Term n) :
    rise (current k M p b c i f e) =
      current k (rise M) (rise p) (rise b) (rise c) (rise i) (rise f) (rise e) := by
  unfold current
  rw [riseSnapshot]
  simp only [rise,savedPage,afterBirth,enlarged,Permanent.glue,arrows,tag,pair,fst,
    Term.rename_ternary,Term.rename_binary,Term.rename_unary,Term.rename_zero]

def birth (M c i f e : Term n) (old : Proof Δ (Context.checks N q (snapshot k p b) log w ctx xs cs)) :
    Proof Δ (Context.checks N q (current k M p b c i f e) log w ctx xs cs) := by
  refine Move.keep ?_ ?_ ?_ old
  · rw [riseSnapshot,riseCurrent]
    exact keepLive _ _ _ _ _ _ _ _ _
  all_goals simp only [riseSnapshot,riseCurrent]; exact directed _ _ _ _ _ _ _ _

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
