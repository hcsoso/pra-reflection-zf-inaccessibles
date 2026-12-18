import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReturnChecks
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

namespace Returning
open Path.Retain
open Reindex
variable {ρ : Program 2}

def physicalPolicy (ρ : Program 2) : ReturnChecks.Preserved ρ Path.Retain.Check.physical where
  read tree chk := .conjRight (Head.read tree chk)
  make dir tree chk kids :=
    Ledger.Physical.make _ _ (.conjIntro (Ledger.Physical.transfer (.conjLeft (.conjLeft dir))
      (.conjLeft (.conjRight (.conjRight (.conjRight dir)))) (.conjLeft (Head.read tree chk))) kids)

def labelPolicy (ρ : Program 2) : ReturnChecks.Preserved ρ Path.Retain.Check.ledger where
  read tree chk := .conjRight (Unary.readTree tree chk)
  make dir tree chk kids :=
    TreeCheck.make _ _ (.conjIntro (Ledger.Facts.transfer (.conjRight (.conjLeft dir))
      (.conjLeft (.conjRight (.conjRight (.conjRight dir)))) (.conjLeft (.conjRight (.conjRight dir)))
      (.refl _) (.conjLeft (Unary.readTree tree chk))) kids)

def transfer (phys : Proof Δ (Ledger.Floyd.physical s)) (color : Proof Δ (Color.coherent s))
    (matched : Proof Δ (PhysicalReturn.matchAt s y v g f))
    (old : Proof Δ (Parametric.valid ρ N p s log y g x c))
    (ok : Proof Δ (Head.guards labels s c)) :
    Proof Δ (Head.guards labels s (Path.Retain.rebuild .zero v f x c .zero y g)) := by
  have dir : Proof Δ (ReturnChecks.aligned s y v g f) := .conjIntro (.conjIntro phys color) (.conjRight matched)
  exact .conjIntro
    (ReturnChecks.preserve (key := .zero) (physicalPolicy ρ) dir old (.conjLeft ok))
    (ReturnChecks.preserve (key := labels) (labelPolicy ρ) dir old (.conjRight ok))

def receiveLaw (k : Nat) (N p s log labels y g x c v f : Term n) :=
  let out := Path.Retain.rebuild .zero v f x c .zero y g
  Formula.imp (Ledger.Floyd.physical s) (.imp (Color.coherent s)
    (.imp (PhysicalReturn.matchAt s y v g f)
      (.imp (Parametric.valid (Nested.test k) N p s log y g x c)
        (.imp (Head.guards labels s c)
          (.conj (Parametric.valid (Nested.test k) N p s log v f x out)
            (Head.guards labels s out))))))

def receiveProof (k : Nat) (N p s log labels y g x c v f : Term n) :
    Proof Δ (receiveLaw k N p s log labels y g x c v f) := by
  unfold receiveLaw
  repeat apply Proof.impIntro
  exact .conjIntro
    (PhysicalReturn.rebuildValid (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))))
    (transfer (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))) (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero)))) (ρ := Nested.test k) (N := N) (p := p) (log := log)
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))

def receiveInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (receiveLaw k (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact receiveProof k _ _ _ _ _ _ _ _ _ _ _

end Returning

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
