import TimeTravelZF.BoundaryTableNestedLinkedRoute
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
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Prepare

/-- Ordinary continuations go through selection. The zero continuation
is a service and receives the complete packet and the new register. -/
def branchWord (q : Term n) := snd (fst (snd q))

def dispatch (k : Nat) (service : Program 3) (clock row g : Term n) :=
  let raw := Term.binary (Restart.program k) g (snd row)
  Path.pick (Commute.delta (branchWord raw) .zero)
    (.ternary service clock row g)
    (.ternary router g (fst row) (.binary (Restart.select k) g (snd row)))

def callback (k : Nat) (service : Program 3) : Program 3 :=
  Test.term (dispatch k service (.var 0) (.var 1) (.var 2))

def update (k : Nat) (service fallback : Program 3) :=
  switchAt 15 (callback k service) fallback

def dispatchEq (k : Nat) (service fallback : Program 3) (clock v g x : Term n) :
    let row := pair v (tagged 14 x)
    Proof Δ (.eq (.ternary (update k service fallback) clock row g)
      (dispatch k service clock row g)) := by
  let row := pair v (tagged 14 x)
  have e := Test.termEq (Δ := Δ) (Generate.triple clock row g)
    (dispatch k service (.var 0) (.var 1) (.var 2))
  simp only [dispatch,branchWord,Path.pick,Commute.delta,fst,snd,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at e
  exact (hit 14 _ _ _ _ _ _).eqTrans e

def wordEq (pc x w ctx xs cs log shelf : Term n) :
    Proof Δ (.eq (branchWord (Decode.branch pc x w ctx xs cs log shelf)) x) := by
  have r : Proof Δ (.eq (snd (Decode.branch pc x w ctx xs cs log shelf))
      (pair (pair pc x) (pair w (pair (pair ctx xs) (pair cs (pair log shelf)))))) :=
    pairFields.right _ _
  exact (mapOne .rightCode ((mapOne .leftCode r).eqTrans (pairFields.left _ _))).eqTrans
    (pairFields.right _ _)

variable {service fallback : Program 3}

def packetEq (clock v g x : Term n)
    (h : Proof Δ (.eq (branchWord (.binary (Restart.program k) g (tagged 14 x))) y)) :
    let row := pair v (tagged 14 x)
    Proof Δ (.eq (.ternary (update k service fallback) clock row g)
      (Path.pick (Commute.delta y .zero) (.ternary service clock row g)
        (.ternary router g v (.binary (Restart.select k) g (tagged 14 x))))) := by
  have r : Proof Δ (.eq (snd (pair v (tagged 14 x))) (tagged 14 x)) := pairFields.right _ _
  have e := (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode
    (mapTwo (Restart.program k) (.refl g) r)))).eqTrans h
  exact (dispatchEq _ _ _ _ _ _ _).eqTrans (mapThree .ifZero
    (mapTwo .add (mapTwo .sub e (.refl _)) (mapTwo .sub (.refl _) e))
    (.refl _) (mapThree router (.refl _) (pairFields.left _ _)
      (mapTwo (Restart.select k) (.refl _) r)))

end Prepare

end Selected

end Source

end Edges

end Active

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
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
