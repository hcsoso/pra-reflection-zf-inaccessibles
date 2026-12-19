import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetQuote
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

open LeastLeaf (chain TowerCovered)

def pairHandler : Handler k init rest fallback scanner :=
  Handler.first InsertCode.handler CollectCode.handler

def discharge
    (off : Proof Δ (enabledAt (pairHandler (k := k) (init := init) (rest := rest)
      (fallback := fallback) (scanner := rules k.pred)).gate u).neg) :
    Proof Δ (.conj (ruleAt (Leaf.rule 18 Leaf.insertKeys) (rules k.pred) u).neg
      (ruleAt Replace.rule (rules k.pred) u).neg) := by
  have miss := Handler.remaining InsertCode.handler CollectCode.handler off
  exact .conjIntro (Handler.excludes _ _ (.conjLeft miss)) (Handler.excludes _ _ (.conjRight miss))

variable (base : Menu.Entry k init (LeastLeaf.chain k rest) (rules k.pred))

def replies := ArithmeticLeaf.catalogueReply (LeastLeaf.installed base)

def compiled : Handler k init (tickets (LeastLeaf.chain k rest)) (replies base) (rules k.pred) :=
  Handler.first pairHandler (Menu.loopHandler (ArithmeticLeaf.complete (LeastLeaf.installed base)).entry)

def resolve (tower : TowerCovered k)
    (old : Proof Δ (atBranch k init (tickets (LeastLeaf.chain k rest)) (replies base) (rules k.pred) a table u))
    (off : Proof Δ (enabledAt (compiled base).gate u).neg) : Proof Δ .falsum := by
  let E := (ArithmeticLeaf.complete (LeastLeaf.installed base)).entry
  have both := Handler.remaining pairHandler (Menu.loopHandler E) off
  have neg := discharge (.conjLeft both)
  have miss := Handler.remaining (Scan.handler k init (tickets (LeastLeaf.chain k rest)) (replies base) (rules k.pred))
    (Menu.install (Menu.build E (Menu.catalogue k))) (.conjRight both)
  have exhausted : Proof Δ (LeastLeaf.exhausted base u) :=
    .conjIntro (Scan.eliminate (.conjLeft miss)) (.conjRight miss)
  apply LeastLeaf.resolve base tower old exhausted
  · intro q br h
    cases br
    case insert =>
      exact .impIntro (.impElim (PRA.under _ (.conjLeft neg)) (switchScanner (.logical (.premise .zero))))
    case collection =>
      exact .impIntro (.impElim (PRA.under _ (.conjRight neg)) (switchScanner (.logical (.premise .zero))))
    all_goals exact False.elim h
  · intro z A at₀ _ h
    obtain ⟨t,o,m,g⟩ := z
    cases t
    case insertFailures => exact .impElim (PRA.under A (.conjLeft neg)) (insertQuoted at₀)
    case collection => exact .impElim (PRA.under A (.conjRight neg)) (collectQuoted at₀)
    all_goals exact False.elim h

def law (a table j t : Term n) :=
  Formula.imp (atBranch k init (tickets (LeastLeaf.chain k rest)) (replies base) (rules k.pred) a table t)
    (Answer.Queue.legal k init (tickets (LeastLeaf.chain k rest)) (replies base) a j)

def proof (tower : TowerCovered k) (a table j t : Term n) : Proof Δ (law base a table j t) := by
  let P := atBranch k init (tickets (LeastLeaf.chain k rest)) (replies base) (rules k.pred) a table t
  let Q := missed k init (tickets (LeastLeaf.chain k rest)) (replies base) a j
  have old : Proof (Q :: P :: Δ) P := .logical (.premise (.succ .zero))
  have no : Proof (Q :: P :: Δ) Q := .logical (.premise .zero)
  have done := (compiled base).finish old no
  have impossible := resolve base tower (.conjLeft done) (.conjRight (.conjRight done))
  exact .impIntro (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd impossible)))

def inPRA (tower : TowerCovered k) :
    Proof (n := 0) [] (.all (.all (.all (.all (law base (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact proof base tower _ _ _ _


def machine (k : Nat) (init : Program 1) :=
  Menu.empty k init (LeastLeaf.chain k (.zero 3)) (rules k.pred) (.zero 3)

def prefixAt (tower : TowerCovered k)
    (old : Proof Δ (atBranch k init (tickets (LeastLeaf.chain k (.zero 3)))
      (replies (machine k init)) (rules k.pred) a table t)) (j : Term n) :
    Proof Δ (Answer.Queue.legal k init (tickets (LeastLeaf.chain k (.zero 3)))
      (replies (machine k init)) a j) :=
  .impElim (proof (machine k init) tower a table j t) old

def prefixInPRA (k : Nat) (init : Program 1) (tower : TowerCovered k) :
    Proof (n := 0) [] (.all (.all (.all (.all
      (law (machine k init) (.var 3) (.var 2) (.var 1) (.var 0)))))) :=
  inPRA (machine k init) tower

end SetBirth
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
