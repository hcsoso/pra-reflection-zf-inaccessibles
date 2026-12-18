import TimeTravelZF.BoundaryTableNestedLinkedHeadPair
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

namespace Head
variable {op : Program 2}

def physicalAt (run : Proof Δ (Batch.Mixed.Linked.post k policy g i (keyDot (note z)) (markDot (note z)) (Shelf.saved z) (Annotation.origin (note z))
    (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z) (historyA z) (historyB z))) :
    let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
    Proof Δ (Ledger.Floyd.physical (snapshot k dst.log dst.board)) := by
  have ret := Proof.conjRight (Proof.conjRight run)
  have fields := Proof.conjRight (Proof.conjRight ret)
  have eq := Paste.viewEq k (Proof.conjLeft fields) (Proof.conjLeft (Proof.conjRight fields))
  have len := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode eq))
  have diag := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))
  exact Ledger.Floyd.physicalAt (len.eqTrans (Paste.sizeEq _ _ _ _ _))
    (diag.eqTrans (Paste.diagramEq _ _ _ _ _))

def checkAnswer (phys : Proof Δ (Ledger.Floyd.physical (snapshot k dst.log dst.board)))
    (matched : Proof Δ (matchAt k w (targetAt x) z dst))
    (result : Proof Δ (ReturnCode.answer k N table dst.log dst.board log labels
      (Nested.Right.moved k (Shelf.saved z) w) (targetAt x) q)) :
    Proof Δ (guards labels (snapshot k dst.log dst.board) (returnTree k z w (targetAt x) q)) := by
  have data := Proof.conjLeft (Proof.conjRight (Proof.conjRight result))
  have tree := Proof.conjLeft data
  have next := Path.Retain.PhysicalReturn.rebuildValid (h := .zero) (t := .zero) matched tree
  exact insertion (firstArg x) (secondArg x) (bodyArg x) phys (.conjRight matched) tree next (.conjRight data)

def checked (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i x labels w ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let code := Block.exitCode k init rest decide g i
  let q := Term.binary (ReturnCode.direct k) g code
  guards (labelsAfter labels w (bodyArg x)) (snapshot k dst.log dst.board)
    (returnTree k (keyAt x ctx cs) w (targetAt x) q)

def checkReturn (pre : Proof Δ (Selected.entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)) :
    Proof Δ (checked k init rest decide a i x labels w ctx cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  have done := resume pre
  have top := Proof.conjLeft done
  have path := Proof.conjLeft top
  have run := Proof.conjLeft (Proof.conjRight path)
  have neg := evidenceAt pre path
  have caller := Proof.conjRight (Proof.conjRight done)
  have land := arrive (policy := pol) (g := g) (i := Ordinary.bump 3 i) (Proof.conjRight neg)
    (Proof.conjLeft neg) (Proof.conjRight (Proof.conjRight run))
    (Proof.conjLeft caller) (Proof.conjLeft (Proof.conjRight caller))
  exact checkAnswer (physicalAt run) (.conjLeft land) (.conjRight top)

def law (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w y shelf ctx xs cs : Term n) :=
  Formula.imp (Selected.entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)
    (checked k init rest decide a i x labels w ctx cs)

def checkInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (checkReturn (.logical (.premise .zero)))

end Head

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
