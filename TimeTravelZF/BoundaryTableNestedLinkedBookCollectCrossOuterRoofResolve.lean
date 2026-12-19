import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterRoofHandler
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
namespace Common
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)

open Library.Encode (args)
open Separate.Leaf (roofKeys)

def pathKey (i : Nat) (x : Term n) (eq : Proof Δ (.eq x (.numeral i))) :
    Proof Δ (.eq (val (form (.prec (i+1) 0))) (Multi.path x)) := by
  have suc : Proof Δ (.eq (.numeral (i+1)) (plus x .one)) :=
    (mapOne .succ eq.symmEq).eqTrans ((addSucc x .zero).eqTrans (mapOne .succ (addZero _))).symmEq
  exact Library.Encode.tag 2 (Library.Encode.join ((numeralEquation Library.Encode.args (i+1)).eqTrans suc)
    (numeralEquation Library.Encode.args 0))

def quoted {o m i j : Nat} (site : Quoted.At k Δ u ⟨.commonRoof i j,o,m,Γ⟩) :
    Proof Δ (ruleAt rule Replace.scanner u) := by
  have ok := site.valid.2
  simp only [Aux.Tree.check,Aux.containsAt_iff] at ok
  let d : Term n := pair (.numeral i) (.numeral j)
  let g := Read.context u
  have key : Proof Δ (.eq (val (form (Aux.common i j).neg))
      (.unary (roofKeys.head (by decide)) d)) :=
    (Library.Encode.tag 8 (Library.Encode.tag 10 (Library.Encode.tag 9 (Library.Encode.join
      (Library.Encode.tag 3 (numeralEquation Library.Encode.args 0)) (Library.Encode.tag 9 (Library.Encode.join
        (pathKey i (fst d) (pairFields.left _ _)) (pathKey j (snd d) (pairFields.right _ _)))))))).eqTrans
      (Cert.Vault.roofKey d).symmEq
  have shape := site.eq.eqTrans (Library.Encode.cell 0
    (Library.Encode.tag 17 (Library.Encode.join (numeralEquation Library.Encode.args i) (numeralEquation Library.Encode.args j)))
    site.same Library.Encode.zero Library.Encode.zero)
  exact Quoted.onCell shape ((Separate.Leaf.test 17 roofKeys (Separate.Leaf.cell 17 d g) _ _
    (cellArgument .zero 17 d g .zero .zero) (cellContext _ _ _ _ _)).intro
    (.conjIntro (.refl _) (.conjIntro (Library.Encode.presentAt site.same ok key) (.refl _))))

variable (base : Menu.Entry k init (chain k rest) (rules k.pred))

def entries := Menu.first (handler k init rest (rules k.pred)) base
def installed := DownLeaf.installed (entries base)
def exhausted (u : Term n) := DownLeaf.exhausted (entries base) u
variable {R₀ : Formula n}

def keep (off : Proof Δ (exhausted base u))
    (hit : Proof Δ (enabledAt (Menu.gate base.key) u)) : Proof Δ R₀ :=
  DownLeaf.keep (entries base) off (Menu.back _ base hit)

def excludeRoof (off : Proof Δ (exhausted base u))
    (hit : Proof Δ (ruleAt rule Replace.scanner u)) : Proof Δ R₀ :=
  DownLeaf.keep (entries base) off (Menu.front (handler k init rest (rules k.pred)) base (recognized hit))

def remaining : {q : Program 3} → Replace.Branch q → Prop
  | _, .freshLeaf | _, .insert | _, .collection => True
  | _, _ => False

def pending : Aux.Tree → Prop
  | .insertFailures .. | .collection .. | .regular .. | .bankExists
  | .bankSupply .. | .rowUp .. | .least .. => True
  | _ => False

def Interiors (k : Nat) (Δ : List (Formula n)) (u : Term n) (R₀ : Formula n) :=
  ∀ {z : Site} {A : Formula n}, Quoted.At k (A :: Δ) u z →
    ArithmeticLeaf.Located k z → pending z.tree → Proof (A :: Δ) R₀

def resolve
    (old : Proof Δ (atBranch k init (tickets (chain k rest))
      (ArithmeticLeaf.catalogueReply (installed base)) (rules k.pred) a table u))
    (off : Proof Δ (exhausted base u))
    (leaf : ∀ {q : Program 3} (br : Replace.Branch q), remaining br →
      Proof Δ (.imp (ruleAt q Replace.scanner u) R₀))
    (more : Interiors k Δ u R₀) : Proof Δ R₀ := by
  refine DownLeaf.resolve (entries base) old off ?_ ?_
  · intro q br h
    cases br
    case roof => exact .impIntro (excludeRoof base (PRA.under _ off) (.logical (.premise .zero)))
    case freshLeaf => exact leaf .freshLeaf trivial
    case insert => exact leaf .insert trivial
    case collection => exact leaf .collection trivial
    case trans => exact False.elim h
    case edge => exact False.elim h
    all_goals exact False.elim (by unfold GraphLeaf.Direct.remaining at h; cases h)
  · intro z A at₀ loc h
    obtain ⟨t,o,m,g⟩ := z
    cases t
    case commonRoof => exact excludeRoof base (PRA.under A off) (quoted at₀)
    all_goals first
      | exact more at₀ loc trivial
      | exact False.elim h.2
      | exact False.elim h.1.2
      | exact False.elim h.1.1.2
      | exact False.elim h.1.1.1.1
      | exact False.elim (Bool.false_ne_true h.1.1.1.2.symm)

def roofInPRA :
    Proof (n := 0) [] (.all (.all (.all (.all (Menu.law (ArithmeticLeaf.complete (installed base)).entry
      (.var 3) (.var 2) (.var 1) (.var 0)))))) :=
  Menu.loopInPRA _

end Common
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
