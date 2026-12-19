import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastLookup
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

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Service
namespace Least
namespace Drawing
namespace Route
open Travel.Funding (terminal)
variable {other alternate fallback : Program 3} {next : Term n}

namespace Unified
open TreeScan.Library (startAt)

def sites : Aux.Tree → List Lookup.Entry
  | .least A t => [(A,t)]
  | .cut _ u v => sites u ++ sites v
  | .keep _ u | .unpack _ _ u | .witness _ u | .witnessN _ u => sites u
  | _ => []

theorem included {s z : Site} {path : List Bool} (h : Reach s path z) :
    sites z.tree ⊆ sites s.tree := by
  induction h with
  | here => exact List.Subset.refl _
  | left _ ih => exact fun _ e => List.mem_append_left _ (ih e)
  | right _ ih => exact fun _ e => List.mem_append_right _ (ih e)
  | _ _ ih => exact ih

def catalog : List Lookup.Entry :=
  (Aux.Rows.failure (.var 0), .var 0) :: (Aux.Rows.failure (.var 0), .var 1) ::
    (List.range 13).flatMap fun j => sites (startAt j).tree

theorem contains {j o m : Nat} {A : Aux.F} {t : Aux.Num} {path : List Bool} (lt : j < 13)
    (h : Reach (startAt j) path ⟨.least A t,o,m,Γ⟩) : (A,t) ∈ catalog :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr lt,included h (by simp [sites])⟩))

def request (u : Lookup.Entry) := Signal.requestCode u.2
def responseAt (k : Nat) (u : Lookup.Entry) := Signal.program k u.1 u.2

def send (k : Nat) (other rest : Program 3) :=
  Regular.Initial.send k other (Opcode.choose (Lookup.program request catalog) rest)

def respond (k : Nat) (alternate fallback : Program 3) :=
  Regular.Initial.respond k alternate (Opcode.choose (Lookup.program (responseAt k) catalog) fallback)

def execute {A : Aux.F} {t : Aux.Num} (member : (A,t) ∈ catalog)
    (old : Proof Δ (live k init (emitAt k (send k other rest)) (update k (respond k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (cell : Proof Δ (.eq x (terminal 26 (payload A t) ctx))) :
    Proof Δ (instructions k init (send k other rest) (respond k alternate fallback)
      A t a i log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf)) := by
  have step := Controller.output (Opcode.queued old cell)
  refine Proof.conjIntro ((Proof.conjLeft step).eqTrans ?_) ((Proof.conjRight step).eqTrans ?_)
  · refine (Regular.Initial.emit3 k other _ _ _ _ _).eqTrans ?_
    refine (bypass _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Opcode.select _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Lookup.select request member _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    exact Signal.requestEq t _ _ _ pc x w ctx xs cs log shelf
  · refine (Regular.Initial.reply3 k alternate _ _ _ _ _).eqTrans ?_
    refine (bypass _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Opcode.select _ _ _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    refine (Lookup.select (responseAt k) member _ _ _ pc w xs cs log shelf cell).eqTrans ?_
    exact Signal.read k A t _ _ _ _ pc x w ctx xs cs log shelf

end Unified
end Route
end Drawing
end Least
end Service
end Collection

end Book

end Tail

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
