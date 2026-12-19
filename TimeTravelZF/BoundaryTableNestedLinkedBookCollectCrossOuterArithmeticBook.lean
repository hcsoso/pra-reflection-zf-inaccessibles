import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterArithmeticEntry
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

open Read (subject)
open Forward (tickets)
open Source.Quote (addr)
open Theory.Compile.TowerReplay (rules)

def matchesAt (e : Stock.Entry) (x ctx : Term n) :=
  Formula.conj (.eq x (val (addr e.tree e.ctx))) (.eq ctx (Stock.ctxAt e .zero .zero))

def Covers (k : Nat) (init : Program 1) (rest scanner : Program 3) (key : Program 2) (e : Stock.Entry) :=
  ∀ {m : Nat} {Ξ : List (Formula m)} {fallback : Program 3} {a table u : Term m},
    Proof Ξ (atBranch k init (tickets (extra rest)) fallback scanner a table u) →
    Proof Ξ (matchesAt e (subject u) (Read.context u)) →
    Proof Ξ (enabledAt (Menu.gate key) u)

structure Single (k : Nat) (init : Program 1) (rest scanner : Program 3) (e : Stock.Entry) where
  entry : Menu.Entry k init (extra rest) scanner
  covers : Covers k init rest scanner entry.key e

def exclude {o m : Nat} {R₀ : Formula n}
    (old : Proof Δ (atBranch k init rest fallback scanner a table u))
    (same : Proof Δ (.eq (val (Library.Encode.env Γ)) (Read.context u)))
    (bad : (Aux.Tree.nonzero aa eqn).check o m Γ = true) : Proof Δ R₀ := by
  have both := Replay.recover (Proof.conjLeft old)
  have pre := Proof.conjLeft both
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft pre)))
  have chk := Proof.conjLeft (Proof.conjRight (Proof.conjRight pre))
  have deep := Proof.conjRight (Proof.conjRight both)
  exact impossible (.conjIntro rows (.conjIntro chk deep)) same bad

def single (k : Nat) (init : Program 1) (rest scanner : Program 3) (e : Stock.Entry)
    (valid : e.valid) : Single k init rest scanner e := by
  obtain ⟨t,Γ⟩ := e
  have arith := valid.1
  have ok := valid.2 0 0
  cases t
  case calculate a b eqn =>
    let datum := Action.computeEq a b
    have good : (datum.tree eqn).check 0 0 Γ = true := ok
    exact ⟨Action.handler k init rest scanner good,fun _ site =>
      Action.recognized good site⟩
  case rowEq a b idx eqn =>
    let datum := Action.row a b idx
    have good : (datum.tree eqn).check 0 0 Γ = true := ok
    exact ⟨Action.handler k init rest scanner good,fun _ site =>
      Action.recognized good site⟩
  case nonzero a eqn =>
    refine ⟨Menu.empty k init (extra rest) scanner (.zero 3),?_⟩
    intro m Ξ fallback a₀ table u old site
    exact exclude (aa := a) (eqn := eqn) (Γ := Γ) (o := 0) (m := 0) old
      (Proof.conjRight site).symmEq ok
  all_goals exact False.elim (Bool.false_ne_true arith)

structure Compiled (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (rows : List Stock.Entry) where
  entry : Menu.Entry k init (extra rest) scanner
  covers : ∀ e ∈ rows, Covers k init rest scanner entry.key e

inductive Signature where
  | calculation (a b : Aux.Num) (e : Aux.Equation)
  | nonzero (a : Aux.Num) (e : Aux.Equation)
  | row (a b : Aux.Num) (j : Nat) (e : Aux.Equation)
  | junk
  deriving DecidableEq

def signature : Aux.Tree → Signature
  | .calculate a b e => .calculation a b e
  | .nonzero a e => .nonzero a e
  | .rowEq a b i e => .row a b i e
  | _ => .junk

def recoverTree : Signature → Aux.Tree
  | .calculation a b e => .calculate a b e
  | .nonzero a e => .nonzero a e
  | .row a b i e => .rowEq a b i e
  | .junk => .bankExists

def indexKey (z : Stock.Entry) := (signature z.tree,z.ctx)
def decodeKey (i : Signature × Aux.Ctx) : Stock.Entry := ⟨recoverTree i.1,i.2⟩

theorem decode_key (e : Stock.Entry) (ok : e.valid) : decodeKey (indexKey e) = e := by
  obtain ⟨t,Γ⟩ := e
  have good := ok.1
  cases t <;> first | rfl | exact False.elim (Bool.false_ne_true good)

def compile (base : Menu.Entry k init (extra rest) scanner)
    (rows : List Stock.Entry) (valid : Stock.Valid rows) :
    Compiled k init rest scanner rows := by
  match rows with
  | [] => exact ⟨base,fun _ h => False.elim (List.not_mem_nil h)⟩
  | e :: tail =>
    let head := single k init rest scanner e (valid _ (List.mem_cons_self ..))
    let more := compile base tail (fun z h => valid z (List.mem_cons_of_mem _ h))
    refine ⟨Menu.first head.entry more.entry,?_⟩
    intro z hz m Ξ fallback a table u old site
    by_cases agree : indexKey z = indexKey e
    · have eq := (decode_key z (valid z hz)).symm.trans
        ((congrArg decodeKey agree).trans (decode_key e (valid e (List.mem_cons_self ..))))
      subst z
      exact Menu.front _ _ (head.covers old site)
    · have mem := (List.mem_cons.mp hz).resolve_left (fun eq => agree (congrArg indexKey eq))
      exact Menu.back _ _ (more.covers z mem old site)
termination_by structural rows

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
