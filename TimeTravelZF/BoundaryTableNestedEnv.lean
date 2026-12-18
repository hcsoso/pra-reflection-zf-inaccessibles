import TimeTravelZF.BoundaryTableNestedCompare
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

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}


def moved (k : Nat) (v y : Term n) :=
  Env.packed (fst y) (fst (snd y)) (fst (snd (snd y)))
    (pair (translated k v (Env.obj y)) (Env.nums y))

def projections (k : Nat) (v y : Term n) :
    Proof Δ (.conj (.eq (Env.obj (moved k v y)) (translated k v (Env.obj y)))
      (.eq (Env.nums (moved k v y)) (Env.nums y))) :=
  Env.unpack (.refl _)

def moveExt (num : Bool) (k : Nat) (v y x : Term n) :
    Proof Δ (.eq (moved k v (Env.extended num y x))
      (Env.extended num (moved k v y) (if num then x else Merge.image k v x))) := by
  have srcEq := Reframe.extend (Δ := Δ) num y x
  have dstEq : Proof Δ (.eq (moved k v y) (Env.packed (fst y) (fst (snd y))
      (fst (snd (snd y))) (pair (translated k v (Env.obj y)) (Env.nums y)))) := .refl _
  have proj := projections (Δ := Δ) k v y
  have ext := Env.extendEq (Δ := Δ) num y x
  refine Proof.eqTrans ?_ (Reframe.extend _ _ _).symmEq
  refine mapTwo .pairCode ((leftField srcEq).eqTrans (leftField dstEq).symmEq)
    (mapTwo .pairCode ((leftField (rightField srcEq)).eqTrans (leftField (rightField dstEq)).symmEq)
    (mapTwo .pairCode ((leftField (rightField (rightField srcEq))).eqTrans
      (leftField (rightField (rightField dstEq))).symmEq) (mapTwo .pairCode ?_ ?_)))
  · refine Proof.eqTrans (mapTwo (Machine.Trip.slots k) (.conjLeft ext) (.refl _)) ?_
    cases num
    · exact (mappedCons (Machine.Trip.shift k) x (Env.obj y) (Merge.count v)).eqTrans
        (mapTwo .nodeCode (.refl _) (Proof.conjLeft proj).symmEq)
    · exact (Proof.conjLeft proj).symmEq
  · refine Proof.eqTrans (.conjRight ext) ?_
    cases num
    · exact (Proof.conjRight proj).symmEq
    · exact mapTwo .nodeCode (.refl _) (Proof.conjRight proj).symmEq

def moveReceiver (v a d pivot h z : Term n)
    (old : Proof Δ (Joint.valid f g (snapshot k p b) m (Env.obj y))) :
    Proof Δ (Joint.valid f g (snapshot k p (Merge.output k v b (Travel.fields a d pivot h z)))
      (translated k v m) (Env.obj (moved k v y))) := by
  have next := joint v a d pivot h z old
  have eq := Proof.conjLeft (projections (Δ := Δ) k v y)
  exact .conjIntro (Pass.bindings (.refl _) eq (.conjLeft next))
    (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) eq (.refl _)) (.conjRight next))

end Right
end Nested

end TableCopy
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
