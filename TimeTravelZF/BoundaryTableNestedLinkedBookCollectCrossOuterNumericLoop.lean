import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterNumericCatalogue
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
namespace Menu
open TreeScan.Orient (selectYes selectNo)
open Forward (tickets)
open Read (subject)
variable {test₀ : Program 2}
open Theory.Compile.TowerReplay (rules)
open Forward (tickets)
variable (base : Entry k init rest (rules k.pred))
variable {R₀ : Formula n}

def remaining : Aux.Tree → Prop
  | .witnessN .. | .instanceN .. => False
  | t => Quoted.remaining t

def Interiors (k : Nat) (Δ : List (Formula n)) (u : Term n) (R₀ : Formula n) :=
  ∀ {z : Site} {A : Formula n}, Quoted.At k (A :: Δ) u z → remaining z.tree → Proof (A :: Δ) R₀

def dispatch {z : Site} (h : Quoted.At k Δ u z) (listed : atSite z ⊆ catalogue k)
    (off : Proof Δ (Scan.exhausted (rules k.pred) u))
    (miss : Proof Δ (enabledAt (gate (build base (catalogue k)).key) u).neg)
    (more : remaining z.tree → Proof Δ R₀) : Proof Δ R₀ := by
  apply Quoted.dispatch h off
  intro rest₀
  obtain ⟨t,o,m,G⟩ := z
  cases t
  case witnessN => exact .absurd (.impElim miss (available base h listed))
  case instanceN => exact .absurd (.impElim miss (instanceAvailable base h listed))
  all_goals exact more rest₀

def books (off : Proof Δ (Scan.exhausted (rules k.pred) u))
    (miss : Proof Δ (enabledAt (gate (build base (catalogue k)).key) u).neg)
    (more : Interiors k Δ u R₀) :
    Library.Cases Δ (Read.subject u) (Read.context u) R₀ := by
  apply Library.useChecked
  intro idx p lt z path ok
  let A := Formula.conj (.eq (Read.subject u) (Library.address (idx,p)))
    (.eq (TreeScan.ctx (Read.subject u)) (Read.context u))
  have h := Quoted.ordinary (k := k) (u := u) idx lt path ok
    (show Proof (A :: Δ) A from .logical (.premise .zero))
  exact .impIntro (dispatch base h (ordinary lt path) (PRA.under A off) (PRA.under A miss) (more h))

def towerCases (off : Proof Δ (Scan.exhausted (rules k.pred) u))
    (miss : Proof Δ (enabledAt (gate (build base (catalogue k)).key) u).neg)
    (more : Interiors k Δ u R₀) :
    Theory.Compile.TowerReplay.Cases k.pred Δ (Read.subject u) (Read.context u) R₀ := by
  intro p z path ok
  let A := Formula.conj (.eq (Read.subject u) (Library.Encode.code z))
    (.eq (Read.context u) (val (Library.Encode.env z.gamma)))
  have h := Quoted.tower (u := u) path ok (show Proof (A :: Δ) A from .logical (.premise .zero))
  exact .impIntro (dispatch base h (tower path) (PRA.under A off) (PRA.under A miss) (more h))


def policyReply := (build base (catalogue k)).reply

def loopHandler : Handler k init (tickets rest) (policyReply base) (rules k.pred) :=
  Handler.first (Scan.handler k init (tickets rest) (policyReply base) (rules k.pred))
    (install (build base (catalogue k)))

def exhausted (u : Term n) :=
  Formula.conj (Scan.exhausted (rules k.pred) u)
    (enabledAt (gate (build base (catalogue k)).key) u).neg

def law (a table j t : Term n) :=
  let u := (loopHandler base).run a j t
  Formula.imp (atBranch k init (tickets rest) (policyReply base) (rules k.pred) a table t)
    (.imp (missed k init (tickets rest) (policyReply base) a j)
      (.conj (atBranch k init (tickets rest) (policyReply base) (rules k.pred) a table u)
        (.conj (Internal.lower (fst u) (fst t)) (exhausted base u))))

def proof (a table j t : Term n) :
    Proof Δ (law base a table j t) := by
  let P := atBranch k init (tickets rest) (policyReply base) (rules k.pred) a table t
  let Q := missed k init (tickets rest) (policyReply base) a j
  have old : Proof (Q :: P :: Δ) P := .logical (.premise (.succ .zero))
  have no : Proof (Q :: P :: Δ) Q := .logical (.premise .zero)
  have done := (loopHandler base).finish old no
  have tail := Proof.conjRight done
  have off := Handler.remaining (Scan.handler k init (tickets rest) (policyReply base) (rules k.pred))
    (install (build base (catalogue k))) (.conjRight tail)
  exact .impIntro (.impIntro (.conjIntro (.conjLeft done) (.conjIntro (.conjLeft tail)
    (.conjIntro (Scan.eliminate (.conjLeft off)) (.conjRight off)))))

def resolve (old : Proof Δ (atBranch k init (tickets rest) (policyReply base) (rules k.pred) a table u))
    (off : Proof Δ (exhausted base u))
    (stock : Links.ArithmeticCases Δ (subject u) (Read.context u) R₀)
    (leaf : ∀ {q : Program 3} (br : Replace.Branch q), Scan.Terminal br →
      Proof Δ (.imp (ruleAt q Replace.scanner u) R₀))
    (more : Interiors k Δ u R₀) : Proof Δ R₀ :=
  Scan.resolve old (.conjLeft off) ⟨stock,leaf,
    books base (.conjLeft off) (.conjRight off) more,
    towerCases base (.conjLeft off) (.conjRight off) more⟩

def loopInPRA :
    Proof (n := 0) [] (.all (.all (.all (.all (law base (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact proof base _ _ _ _

end Menu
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
