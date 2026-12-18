import TimeTravelZF.BoundarySupplyReturnProgram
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

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace Copy
open ObjectWalk.Joint (mask maskPush)

def maskLaw (op : Program 2) : Travel.Law where
  claim x d _ := .eq (mask (Travel.mapped op x d)) (mask x)
  free _ _ _ := .eq _ _
  subst := by intros; simp only [mask,Travel.mapped,Formula.subst,Term.subst_binary,Term.subst_one]

def maskRules (op : Program 2) : (maskLaw op).Rules where
  nil := by
    intro n Γ d _
    exact mapTwo (Lists.transform (.proj 1)) (mappedNil op d) (.refl _)
  cons := by
    intro n Γ a x d _ ih
    exact (mapTwo (Lists.transform (.proj 1)) (mappedCons op a x d) (.refl .one)).eqTrans
      ((maskPush _ _).eqTrans ((mapTwo .nodeCode (.refl _) ih).eqTrans (maskPush _ _).symmEq))

def maskEq (k : Nat) (v m : Term n) :
    Proof Δ (.eq (mask (translated k v m)) (mask m)) :=
  (maskLaw _).prove (maskRules (Machine.Trip.shift k)) m (Merge.count v) .zero

def newKey (k : Nat) (v q A c C : Term n) :=
  roof A (remaining c q) (translated k v C)

def selected (v q A c : Term n)
    (hist : Proof Δ (.eq (Travel.history a) C))
    (old : Proof Δ (ObjectWalk.Mixed.exactRows (snapshot k p b) past a pivot h h m))
    (lt : Proof Δ (Inputs.inRange h i)) :
    Proof Δ (Travel.slot (Travel.history (newKey k v q A c C)) (Env.get h i)
      (Merge.image k v (Env.get m i))) := by
  have slot := Rows.selected (Proof.conjRight old) lt
  have hit := (mapTwo Lists.lookup hist.symmEq (.refl _)).eqTrans slot
  exact (mapTwo Lists.lookup (historyEq _ _ _) (.refl _)).eqTrans (savedSlot k v hit)

def one (v q A c : Term n)
    (hist : Proof Δ (.eq (Travel.history a) C))
    (old : Proof Δ (ObjectWalk.Mixed.exactRows (snapshot k p b) past a pivot h h m))
    (lt : Proof Δ (Inputs.inRange h i)) :
    Proof Δ (Travel.Agreement.linked (snapshot k p (Merge.output k v b q)) past
      (newKey k v q A c C) pivot (Env.get h i) (Env.get h i) (Merge.image k v (Env.get m i))) := by
  have row := Rows.read (Proof.conjLeft old) lt
  have bounds := Proof.conjRight (.conjRight row)
  have hy := replaceBound (Prefix.Check.countEq (archive k p) k b) (.refl _)
    (Proof.conjLeft (.conjRight (.conjRight bounds)))
  have target := Prefix.Check.live (archive k p) (Reserve.moved v q hy)
  have self := changeMem (mapOne .leftCode (Prefix.Check.graphEq (archive k p) k _)) (Merge.copySelf v q hy)
  exact Travel.Agreement.link (.conjLeft row) (selected v q A c hist old lt) (.conjLeft bounds)
    target target self

def slotEq (k : Nat) (v : Term n) (len : Proof Δ (.eq (size m) (size h)))
    (lt : Proof Δ (Inputs.inRange h i)) :
    Proof Δ (.eq (Merge.image k v (Env.get m i)) (Env.get (translated k v m) i)) :=
  (Inputs.value (savedSlot k v (Inputs.available (replaceBound len.symmEq (.refl _) lt)))).symmEq

def rows (v q A c : Term n)
    (hist : Proof Δ (.eq (Travel.history a) C))
    (old : Proof Δ (ObjectWalk.Mixed.exactRows (snapshot k p b) past a pivot h h m)) :
    Proof Δ (ObjectWalk.Mixed.exactRows (snapshot k p (Merge.output k v b q)) past
      (newKey k v q A c C) pivot h h (translated k v m)) := by
  have len := Proof.conjLeft (.conjRight (.conjLeft old))
  have moved := (View.mappedSize (Δ := Δ) (Machine.Trip.shift k) m (Merge.count v)).eqTrans len
  refine .conjIntro (Inputs.build (.refl _) moved (.impIntro ?_))
    (Inputs.build moved moved (.impIntro ?_))
  · exact Inputs.change (.refl _) (.refl _) (slotEq k v (PRA.under _ len) assumeEq)
      (Rows.encode (one v q A c (PRA.under _ hist) (PRA.under _ old) assumeEq))
  · exact Inputs.change (.refl _) (slotEq k v (PRA.under _ len) assumeEq)
      (slotEq k v (PRA.under _ len) assumeEq)
      (Rows.lookupRow (selected v q A c (PRA.under _ hist) (PRA.under _ old) assumeEq))

end Copy
end OrdinaryCall
end Birth
end Opening
end Physical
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
