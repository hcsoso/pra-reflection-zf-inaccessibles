import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGraphTickets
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
namespace GraphLeaf
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)

def afterBirthPhysical (ar : Term n) (eq : Proof Δ (.eq B (afterBirth k N p b c (tag i f e)))) :
    Proof Δ (Floyd.physical (Prefix.Check.paged ar k B)) := by
  have len := (Prefix.Check.countEq (Δ := Δ) ar k B).eqTrans ((mapOne (Machine.width k) eq).eqTrans
    ((widthAfter k N p b c i f e).eqTrans (newWidth k N p b c i f e).symmEq))
  have board := eq.eqTrans (afterEq k N p b c i f e)
  have graphEq := (mapOne .leftCode ((mapOne .rightCode board).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  have diagram := (Prefix.Check.graphEq (Δ := Δ) ar k B).eqTrans
    (graphEq.eqTrans (Permanent.closeEq _ _ _ _))
  exact Floyd.physicalAt len diagram

def roofsPhysical (ar : Term n) (k : Nat) (N p b i : Term n) (len : Nat)
    (eq : Proof Δ (.eq B (Series.body k N p b i (len+1)))) :
    Proof Δ (Floyd.physical (Prefix.Check.paged ar k B)) :=
  afterBirthPhysical (k := k) (N := N) (p := Series.logAt k N p b i len)
    (b := Series.body k N p b i len) (c := Series.flag len) (i := i) (f := .one)
    (e := .binary (Machine.upperEdges k) (Series.body k N p b i len) i) ar eq

def pairPhysical (move : Proof Δ (Batch.Mixed.pairResult k policy g i)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (Floyd.physical (snapshot k dst.log dst.board)) :=
  let src := Batch.Mixed.now k policy g i
  let b := src.board
  roofsPhysical _ k (header g).budget src.log
    (chargedBody (fst b) (parts b) (companions b) (charge b) (pointer b)) .zero 1
    (.conjLeft (.conjRight (.conjRight (.conjRight move))))

def pairDiagonal (move : Proof Δ (Batch.Mixed.pairResult k policy g i)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (Color.Checked.diagonal (snapshot k dst.log dst.board)) :=
  let src := Batch.Mixed.now k policy g i
  let b := chargedBody (fst src.board) (parts src.board) (companions src.board)
    (charge src.board) (pointer src.board)
  afterDiagonal (k := k) (N := (header g).budget)
    (p := Series.logAt k (header g).budget src.log b .zero 1)
    (b := Series.body k (header g).budget src.log b .zero 1) (c := Series.flag 1) (i := .zero) (f := .one)
    (e := .binary (Machine.upperEdges k) (Series.body k (header g).budget src.log b .zero 1) .zero)
    _ (.conjLeft (.conjRight (.conjRight (.conjRight move))))

def afterPair {out value₀ cert₀ : Term n}
    (old : Proof Δ (Replay.active k init (issuing k (tickets rest)) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init (issuing k (tickets rest))
      (respond k fallback)) a i table log labels tape w shelf ctx xs cs))
    (pulse : Proof Δ (Forward.result k init rest fallback scanner a i table log labels shelf pc x w ctx xs cs))
    (denied : Proof Δ (mem ctx (Exit.neg out)))
    (route : ∀ (i v g reg : Term n), Proof Δ (.eq
      (.ternary fallback (pair i reg) (pair v (Decode.branch pc x w ctx xs cs log shelf)) g)
      (Synthesis.request (TreeScan.push out ctx) (TreeScan.push cert₀ cs) out log shelf
        (Decode.branch pc x w ctx xs cs log shelf))))
    (make : ∀ {N p b : Term n},
      Proof Δ (Floyd.physical (snapshot k p b)) →
      Proof Δ (Color.Checked.diagonal (snapshot k p b)) →
      Proof Δ (Synthesis.ready k N table p b log (size log) w ctx xs cs (padLabels labels 2)) →
      Proof Δ (Synthesis.ready k N table p b log (size log) w (TreeScan.push out ctx)
        (TreeScan.push value₀ xs) (TreeScan.push cert₀ cs) (padLabels labels 2)))
    (guarded : ∀ {N p b : Term n},
      Proof Δ (Floyd.physical (snapshot k p b)) →
      Proof Δ (Synthesis.ready k N table p b log (size log) w ctx xs cs (padLabels labels 2)) →
      Proof Δ (Vault.checked k (padLabels labels 2) (padLabels tape 2) (snapshot k p b) w ctx xs cs) →
      Proof Δ (Vault.checked k (padLabels labels 2) (padLabels tape 2) (snapshot k p b) w
        (TreeScan.push out ctx) (TreeScan.push value₀ xs) (TreeScan.push cert₀ cs))) :
    Proof Δ (strong k init (tickets rest) fallback scanner a table
      (Left.Register.pack (.unary .succ i) log (padLabels labels 2) (padLabels tape 2) w shelf
        (TreeScan.push out ctx) (TreeScan.push value₀ xs) (TreeScan.push cert₀ cs) out
        (Decode.branch pc x w ctx xs cs log shelf))) := by
  have ready := Replay.recover old
  have pre := Proof.conjLeft ready
  have r := Proof.conjLeft pre
  have cur := Proof.conjLeft (Proof.conjLeft r)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight cur))
  have move := Proof.conjLeft pulse
  have rows := Unary.carried move len (.conjLeft (.conjRight (.conjRight r)))
    (.conjLeft (.conjRight (.conjRight pre)))
  have site := Proof.conjLeft (Proof.conjRight r)
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have level := Proof.conjLeft (Proof.conjRight (Proof.conjRight frame))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight move))))
  have saved := Proof.conjRight pulse
  have cmd := (Proof.conjRight (Proof.conjRight saved)).eqTrans (route _ _ _ _)
  have guard := carry old move safe
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    (Proof.conjRight (Proof.conjRight (Proof.conjRight guard))))))
  have deep := Proof.conjRight ready
  have ins := make (pairPhysical move) (pairDiagonal move) (.conjIntro (.conjLeft rows)
    (.conjIntro (.conjRight rows) (.conjRight deep)))
  exact ApplyNumber.launch (other := Driver.dispatch k) (rest := Driver.tailAt k (tickets rest))
    (alternate := Driver.response k) (fallback := decision k fallback)
    (.conjIntro (.conjLeft saved) (.conjIntro (.conjLeft (.conjRight saved))
      (.conjIntro (replaceBound grade.symmEq (.refl _) level) cmd))) guard
    (.conjIntro ins (.conjIntro (.conjLeft deep) (.conjIntro (memTail _ denied) (memHead _ _))))
    (guarded (pairPhysical move) (.conjIntro (.conjLeft rows)
      (.conjIntro (.conjRight rows) (.conjRight deep))) checked)


end GraphLeaf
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
