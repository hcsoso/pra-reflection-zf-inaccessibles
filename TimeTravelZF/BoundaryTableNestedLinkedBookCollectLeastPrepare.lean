import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastGuards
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
namespace Initial
open Ledger.Minimum (liftedGoal question argument offerTree)
open Source.Quote (form)

def seed (A : Aux.F) (w d c : Term n) :=
  TreeScan.push (rebuilt (liftedGoal A) d (Ledger.Minimum.frame w .zero) (Cert.pointer c)) .zero

def startLaw (k : Nat) (A : Aux.F) (N table p b log bound labels w d c : Term n) :=
  Formula.imp (Shelf.entry k N table p b log bound w (Exit.neg (Ledger.Minimum.goal A)) d c)
    (Synthesis.ready k N table p b log bound (Ledger.Minimum.frame w .zero)
      (Ledger.Minimum.contextAt A .zero) (TreeScan.push d .zero) (seed A w d c) labels)

def startInPRA (k : Nat) (A : Aux.F) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (startLaw k A (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (ready A _ (start A .zero (.logical (.premise .zero))))

def arguments (i x xs : Term n) :=
  two (argument i x (Env.get xs (.unary .succ i))) (hd xs)

def treesAt (A : Aux.F) (w i x c xs cs : Term n) :=
  let y := Ledger.Minimum.frame w i
  let no := Env.get xs (.unary .succ i)
  let d := rebuilt (question A) no y (Cert.pointer (Env.get cs (.unary .succ i)))
  let pos := offerTree A w i x no (NumericLift.rebuild A y x c) d
  let neg := rebuilt (Ledger.Minimum.goal A) (hd xs) w (Cert.pointer (Env.get cs .zero))
  two pos neg

def prepare (A : Aux.F) (t : Aux.Num)
    (h : Proof Δ (verified k labels N table p b (snapshot k p b) log bound w (val (form (A.instN t))) x c))
    (rows : let j := Term.unary .succ (Truth.value w t)
            Proof Δ (Shelf.valid k N table p b log bound (Ledger.Minimum.frame w j)
              (Ledger.Minimum.contextAt A j) xs cs)) :
    let i := Truth.value w t
    Proof Δ (Synthesis.ready k N table p b log bound w (formulas A) (arguments i x xs)
      (treesAt A w i x c xs cs) labels) := by
  have slot := earlier A labels rows (withinSelf (.unary .succ (Truth.value w t)))
  have pos := Ledger.Minimum.NestedAnswer.first A t xs h slot
  exact clashRows pos (receiverAt A labels rows)

def prepareLaw (k : Nat) (A : Aux.F) (t : Aux.Num) (N table p b log bound labels w x c xs cs : Term n) :=
  let i := Truth.value w t
  let j := Term.unary .succ i
  Formula.imp (verified k labels N table p b (snapshot k p b) log bound w (val (form (A.instN t))) x c)
    (.imp (Shelf.valid k N table p b log bound (Ledger.Minimum.frame w j)
      (Ledger.Minimum.contextAt A j) xs cs)
      (Synthesis.ready k N table p b log bound w (formulas A) (arguments i x xs)
        (treesAt A w i x c xs cs) labels))

def prepareInPRA (k : Nat) (A : Aux.F) (t : Aux.Num) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (prepareLaw k A t (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (prepare A t (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Initial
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
