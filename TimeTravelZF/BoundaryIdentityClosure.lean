import TimeTravelZF.BoundaryIdentityView
import TimeTravelZF.TripAgreementProofTreeDepthColorMove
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

namespace Identity
open Travel.Agreement.ProofTree.Depth
variable {T U V M O W X Y Z I : Term n}

def read (ok : Proof Δ (coherent k b)) (hit : Proof Δ (Return.same b x y)) :
    Proof Δ (.conj (inBoard k b x) (.conj (inBoard k b y) (agree k b x b y))) := by
  have ends := Color.pairRead ok hit
  exact .conjIntro (replaceBound (countEq _ _) (.refl _) (.conjLeft ends))
    (.conjIntro (replaceBound (countEq _ _) (.refl _) (.conjLeft (.conjRight ends)))
      (.conjRight (.conjRight ends)))

def sameBirth (ok : Proof Δ (coherent k b)) (hit : Proof Δ (Return.same b x y))
    (first : Proof Δ (Return.ordinary k b x (dot i f t c h)))
    (second : Proof Δ (Return.ordinary k b y (dot j l o r s))) :
    Proof Δ (.conj (.eq i j) (.conj (.eq f l) (.eq t o))) := by
  have facts := read ok hit
  exact equalBirth (.conjLeft facts) (.conjLeft (.conjRight facts)) first second
    (.conjRight (.conjRight facts))

def sameLabel (ok : Proof Δ (coherent k b)) (hit : Proof Δ (Return.same b x y))
    (first : Proof Δ (Return.ordinary k b x (dot i .zero t c h)))
    (second : Proof Δ (Return.ordinary k b y (dot j .zero o r s)))
    (tagged : Proof Δ (Travel.slot L t a)) : Proof Δ (Travel.slot L o a) :=
  (mapTwo Lists.lookup (.refl _) (Proof.conjRight (.conjRight
    (sameBirth ok hit first second))).symmEq).eqTrans tagged

def saturate (graph : Proof Δ (.eq (parts b) (sat d g a)))
    (len : Proof Δ (.eq (width k b) d)) (ok : Proof Δ (good k b g)) :
    Proof Δ (coherent k b) :=
  Color.change (mapOne .leftCode (graph.eqTrans
    (mapThree Diagram.saturate ((countEq _ _).eqTrans len).symmEq (.refl _) (.refl _))))
    (Color.saturate a ok)

def raw (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (.eq (atDot k x b) (label (fst a) (fst (snd a)) (fst (snd (snd a))))) := by
  have e := (mapOne .pred hit).eqTrans (predSucc _)
  have right := mapOne .rightCode e
  have mark := mapTwo .pairCode (mapOne .leftCode e) (mapOne .leftCode right)
  have time := mapOne .leftCode (mapOne .rightCode right)
  exact (mapThree .ifZero hit (.refl _) (.refl _)).eqTrans ((succBranch _ _ _).eqTrans
    (mapTwo .pairCode (mapOne .succ mark) (mapTwo .pairCode time (.refl _))))

def keep (hx : Proof Δ (inBoard k b x))
    (preserve : ∀ {Γ : List (Formula n)} {a : Term n},
      Proof Γ (Return.ordinary k b x a) → Proof Γ (Return.ordinary k u x a)) :
    Proof Δ (.eq (atDot k x b) (atDot k x u)) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have hit := actualSlot (PRA.under _ hx) le
    exact (raw hit).eqTrans (raw (preserve hit)).symmEq
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact (boundary b lt).eqTrans (boundary u lt).symmEq

def extend (ok : Proof Δ (good k b g))
    (grow : ∀ {P : Formula n} {x : Term n}, Proof (P :: Δ) (inBoard k b x) →
      Proof (P :: Δ) (inBoard k u x))
    (preserve : ∀ {Γ : List (Formula n)} {x a : Term n},
      Proof Γ (Return.ordinary k b x a) → Proof Γ (Return.ordinary k u x a)) :
    Proof Δ (good k u g) := by
  refine Color.transport ok ?_
  intro P x lt
  have hx : Proof (P :: Δ) (inBoard k b x) := replaceBound (countEq _ _) (.refl _) lt
  have hy := grow hx
  exact .conjIntro (replaceBound (countEq _ _).symmEq (.refl _) hy)
    (intro hx hy (keep hx preserve))

def birth (N p c i f e : Term n) (ok : Proof Δ (coherent k b)) :
    Proof Δ (coherent k (afterBirth k N p b c (tag i f e))) := by
  let next := afterBirth k N p b c (tag i f e)
  let ys := triple N (pair p b) (pair c (tag i f e))
  have st : Proof Δ (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
  have graph : Proof Δ (.eq (Permanent.glue N p b c (tag i f e)) (fst (parts b))) :=
    mapOne .leftCode (unaryComp .leftCode _ ys (unaryComp .rightCode _ ys (Target.right st)))
  have atNext : Proof Δ (good k next (fst (parts b))) :=
    extend ok (fun hx => replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinNext hx))
      (Frame.birthSlot N p c i f e)
  have readGraph := (leftField (rightField (afterEq (Δ := Δ) k N p b c i f e))).eqTrans
    (Permanent.closeEq _ _ _ _)
  have len := (widthAfter (Δ := Δ) k N p b c i f e).eqTrans (newWidth k N p b c i f e).symmEq
  exact saturate readGraph len (Color.change graph atNext)

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
