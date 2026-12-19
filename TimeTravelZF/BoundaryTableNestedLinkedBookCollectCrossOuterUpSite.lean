import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterUpProtect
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
namespace UpRow
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)



def plan (rest : Program 3) := GraphLeaf.install rest [25]
def chain (k : Nat) (rest : Program 3) := SupplyRow.chain k (plan rest)

def issue (k : Nat) (rest : Program 3) (i v g pc w xs cs log shelf : Term n)
    (op : Proof Δ (WidthScan.atom 25 x)) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (tickets (chain k rest)) i (pair v q) g)
      (Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero))) := by
  let r := SupplyRow.plan (plan rest)
  refine (Common.skipTags (Common.plan k (FreshBank.plan k r)) i v g pc w xs cs log shelf
    op Common.passedTags (by decide)).eqTrans ?_
  refine (Forward.skip (d₁ := 17) (by decide) (Common.high k) (FreshBank.plan k r)
    i v g pc w xs cs log shelf op).eqTrans ?_
  refine (Forward.skip (d₁ := 21) (by decide) (Common.high k) r
    i v g pc w xs cs log shelf op).eqTrans ?_
  refine (Forward.skip (d₁ := 23) (by decide) SupplyRow.issueCode (plan rest)
    i v g pc w xs cs log shelf op).eqTrans ?_
  exact GraphLeaf.selectTicket rest i v g pc w xs cs log shelf op [25] (by decide)

structure Op where
  slot : Nat
  high : Aux.Num
  indexTerm : Aux.Num
  deriving DecidableEq

namespace Op
def tree (op : Op) := Aux.Tree.rowUp op.slot op.high op.indexTerm
def offered (op : Op) : Term n := Depth.Row.supply (.numeral op.slot) (val (num op.indexTerm))
def path (op : Op) (w : Term n) :=
  BankTrace.RowAnchor.path (Facts.pt w (.numeral op.slot)) (Truth.value w op.high)
def dest (op : Op) (w : Term n) :=
  Depth.Row.smallerTree w (.numeral op.slot) (val (num op.indexTerm)) (Truth.value w op.indexTerm) (op.path w)
def answer (op : Op) (w : Term n) := value (Truth.value w op.indexTerm) (op.path w)

open Source.Quote (addr)
open Library.Encode (ident)
variable {op : Op} {o m : Nat}

def test (op : Op) (Γ : Aux.Ctx) (x ctx : Term n) :=
  Formula.conj (.eq x (val (addr op.tree Γ))) (.eq ctx (val (Library.Encode.env Γ)))

def siteKey (op : Op) (Γ : Aux.Ctx) :=
  Inputs.Test.code (op.test Γ (.var 0) (.var 1) (n := 2))

def detect (op : Op) (Γ : Aux.Ctx) (x g : Term n) :
    Inputs.Test.Reflects (Fin.cases x (Fin.cases g Fin.elim0)) (op.siteKey Γ) (op.test Γ x g) := by
  have free : QuantifierFree (op.test Γ (.var 0) (.var 1) (n := 2)) := .conj (.eq _ _) (.eq _ _)
  have ok := Inputs.Test.correct (Fin.cases x (Fin.cases g Fin.elim0)) free
  have eq : (op.test Γ (.var 0) (.var 1)).subst (Fin.cases x (Fin.cases g Fin.elim0)) =
      op.test Γ x g := by
    simp only [test,val,Formula.subst,Term.subst_binary,Term.subst_zero]
    rfl
  rw [eq] at ok
  exact ok


def shape (hit : Proof Δ (op.test Γ x ctx)) :
    Proof Δ (.eq x (Stock.cellTerm .zero
      (tagTerm 25 (pair (.numeral op.slot) (pair (val (num op.high)) (val (num op.indexTerm))))) ctx .zero .zero)) :=
  (Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
    (Library.Encode.tag 25 (Library.Encode.join (numeralEquation Library.Encode.args op.slot)
      (Library.Encode.join (ident (num op.high)) (ident (num op.indexTerm))))) (Proof.conjRight hit).symmEq Library.Encode.zero Library.Encode.zero)

def premises (ok : op.tree.check o m Γ = true)
    (eq : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx)) :
    Proof Δ (.conj (mem ctx (joinCode 5 (val (num op.high)) (.numeral op.slot))) (mem ctx (Exit.neg op.offered))) := by
  simp only [tree,Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  have suc : Proof Δ (.eq (.numeral (op.slot + 1)) (plus (.numeral op.slot) .one)) :=
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))).symmEq
  have top := Links.memberBridge (Library.Encode.presentAt eq ok.1.1.2
    (Library.Encode.tag 5 (Library.Encode.join (ident (num op.high)) (numeralEquation Library.Encode.args op.slot))))
  exact .conjIntro top (Links.memberBridge (Library.Encode.presentAt eq ok.2
    (Library.Encode.tag 8 (Library.Encode.tag 10 (Library.Encode.tag 9 (Library.Encode.join
      (Library.Encode.tag 1 (Library.Encode.join Library.Encode.zero
        ((numeralEquation Library.Encode.args (op.slot+1)).eqTrans suc)))
      (Library.Encode.tag 5 (Library.Encode.join (ident (num op.indexTerm)) Library.Encode.zero))))))))


def send (hit : Proof Δ (op.test Γ x ctx))
    (old : Proof Δ (Replay.active k init (issuing k (tickets (chain k rest))) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs)) :
    Proof Δ (Forward.result k init (chain k rest) fallback scanner a i table log labels shelf pc x w ctx xs cs) := by
  have cell := shape hit
  have queued := Forward.queued (by decide) (by decide) (by decide)
    (Proof.conjLeft (Replay.recover old)) cell
  exact Forward.playWith old (Forward.execute (by decide) (by decide) (Forward.opcode cell) queued)
    (fun i v g => issue k rest i v g pc w xs cs log shelf (Forward.opcode cell))

end Op
end UpRow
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
