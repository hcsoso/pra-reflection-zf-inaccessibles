import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericWitness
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

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace ArithmeticLeaf
open Ledger
open Path.Retain
open Library.Encode (ident)
variable {aa bb : Aux.Num} {eqn : Aux.Equation}

def atOwner (src : Proof Δ (Parametric.Checked.usable ρ N p s log w f x c))
    (ok : Proof Δ (Deep.ok c)) : Proof Δ (Truth.entry w f x) :=
  Truth.reframe (Proof.conjRight (Proof.conjRight src)).symmEq
    (.conjLeft (Nested.Right.ArithmeticCopy.read (.conjLeft src) ok))

/-- The deep certificate refers to its own saved frame, whose numbers
agree with those of the branch at the very same occurrence. -/
def truth (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels)) :
    Proof Δ (Truth.checked w ctx xs cs) := by
  have old := Proof.conjLeft state
  have guard := Proof.conjRight (Proof.conjRight state)
  refine Inputs.build (.conjLeft guard) (.conjLeft (.conjRight guard)) (.impIntro ?_)
  exact Truth.give (atOwner (Parametric.Checked.take (Inputs.atRow (PRA.under _ old) assumeEq))
    ((Deep.testEq _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ guard) assumeEq)))

def impossible {o m : Nat} {R₀ : Formula n}
    (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (bad : (Aux.Tree.nonzero aa eqn).check o m Γ = true) : Proof Δ R₀ :=
  Library.Eval.impossible (Truth.equations (truth state) same) bad

def rowFact (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (hit : Proof Δ (mem ctx (joinCode 5 (val (num aa)) d))) :
    Proof Δ (Subject.valid labels (snapshot k p b) (Facts.pt w d)
      (Inputs.pick ctx xs (joinCode 5 (val (num aa)) d)) (Truth.value w aa)) := by
  have data := Shelf.select (Proof.conjLeft state) hit
  have eq := Proof.conjRight data
  have chk := Proof.conjLeft (Proof.conjRight state)
  have root := Proof.conjLeft (Unary.readTree (Proof.conjLeft data) (TreeCheck.select (.conjRight chk) hit))
  have h := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight root)))) (headEq _ _)
  have numEq := Cert.Vault.Frozen.codeEq (Proof.conjRight eq).symmEq
    (Proof.refl (joinCode 5 (val (num aa)) d))
  exact Subject.change (mapTwo getDefault (Proof.conjLeft eq).symmEq (ProofTree.rightField 5 _ _)) (.refl _)
    ((tailEqOf (tailEqOf numEq)).eqTrans (Facts.closeRow _ _ aa)) h

def calculation (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (ok : eqn.check Γ aa bb = true) :
    Proof Δ (Deep.ok (atom w (joinCode 6 (val (num aa)) (val (num bb))) Calc.unit)) :=
  Deep.leaf (by decide) (Truth.ofAtom (by decide)
    (Library.Encode.tag 6 (Library.Encode.join (ident _) (ident _)))
    (Truth.calculation (truth state) same ok))

def rowEq (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (hit : Proof Δ (mem ctx (joinCode 5 (val (num aa)) d)))
    (ok : eqn.check Γ aa bb = true) :
    Proof Δ (TreeCheck.ok labels (snapshot k p b)
      (atom w (joinCode 5 (val (num bb)) d) (Inputs.pick ctx xs (joinCode 5 (val (num aa)) d)))) := by
  have eq := Library.Eval.frameCalculation (Truth.equations (truth state) same) ok
  have h := Subject.change (.refl _) (.refl _) eq (rowFact state hit)
  exact TreeCheck.leaf (by decide) (Facts.rowAt (a := bb) (.refl _) h)

end ArithmeticLeaf
end Numeric
end Outer
end Vault
end Cross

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
