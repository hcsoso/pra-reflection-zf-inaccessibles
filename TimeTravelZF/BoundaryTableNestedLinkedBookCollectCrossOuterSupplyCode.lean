import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSupplyLanding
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
namespace SupplyRow
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)


structure Op where
  slot : Nat
  indexTerm : Aux.Num
  deriving DecidableEq

namespace Op
def tree (op : Op) := Aux.Tree.bankSupply op.slot op.indexTerm
def offered (op : Op) : Term n := Depth.Row.supply (.numeral op.slot) (val (num op.indexTerm))
def point (op : Op) (w : Term n) := Facts.pt w (.numeral op.slot)
def height (op : Op) (w : Term n) := Paste.rowLevel w (val (num op.indexTerm))
def base (k : Nat) (v : Term n) := width k (debit (Generate.decode v).board)
def proofTree (op : Op) (k : Nat) (v w : Term n) :=
  Depth.Bank.bodyTree w (.numeral op.slot) (val (num op.indexTerm)) (base k v)
    (op.height w) (token (op.point w))
def answer (op : Op) (k : Nat) (v w : Term n) :=
  Depth.Bank.argument (base k v) (op.height w) (token (op.point w))

def request (op : Op) (k : Nat) (v pc x w ctx xs cs log shelf : Term n) :=
  Synthesis.request (TreeScan.push op.offered ctx) (TreeScan.push (op.proofTree k v w) cs)
    op.offered log shelf (Decode.branch pc x w ctx xs cs log shelf)

def layout (op : Op) (k : Nat) : Term 11 :=
  op.request k (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)

def replyCode (op : Op) (k : Nat) := Response.compile (op.layout k)
variable {m₀ : Nat}
theorem proofSubst (σ : Fin n → Term m₀) (op : Op) (k : Nat) (v w : Term n) :
    (op.proofTree k v w).subst σ = op.proofTree k (v.subst σ) (w.subst σ) := by
  simp only [proofTree,Depth.Bank.bodyTree,Depth.Bank.argument,Depth.Bank.trace,Depth.Bank.owner,
    Depth.atom,Depth.pairProof,Depth.Row.supply,base,width,debit,chargedBody,Target.body,Target.pair,parts,companions,charge,
    Command.pointer,controls,Generate.decode,
    height,Paste.rowLevel,Facts.level,Library.Partial.Walk.code,Env.nums,point,Facts.pt,Env.get,
    Env.obj,token,Multi.row,Multi.triple,BankTrace.Span.below,evidencePair,Env.extended,
    val,plus,joinCode,tagTerm,TreeScan.node,Cert.header,TreeScan.push,pair,fst,snd,tl,hd,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst]

theorem inst (op : Op) (k : Nat) (g v reg pc x w ctx xs cs log shelf : Term n) :
    (op.layout k).subst (Response.inputs g v reg pc x w ctx xs cs log shelf) =
      op.request k reg pc x w ctx xs cs log shelf := by
  simp only [layout,request,Service.Least.Output.substRequest,proofSubst,offered,Depth.Row.supply,
    val,plus,joinCode,tagTerm,Term.subst_zero,Term.subst_one,Decode.branch,tagged,TreeScan.push,pair,
    Term.subst_unary,Term.subst_binary,numberSubst,Term.subst,Response.inputs]
  all_goals rfl

def replyEq (op : Op) (k : Nat) (i v g reg pc x w ctx xs cs log shelf : Term n) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (op.replyCode k) (pair i reg) (pair v q) g)
      (op.request k reg pc x w ctx xs cs log shelf)) := by
  have e := Response.read (Δ := Δ) (op.layout k) i v g reg pc x w ctx xs cs log shelf
  rw [inst] at e
  exact e

def register (k : Nat) (init : Program 1) (rest fallback : Program 3) (a i : Term n) :=
  let pol := Block.policyAt k init (issuing k (tickets (chain k rest))) (respond k fallback)
  Batch.Mixed.reg k pol (SourceBudget.input k a) i


def start (op : Op) (k : Nat) (reg i tape pc x log labels w shelf ctx xs cs : Term n) :=
  Left.Register.pack (.unary .succ i) log (Prefix.tags labels (op.height w))
    (RowBatch.blanks tape (op.height w)) w shelf
    (TreeScan.push op.offered ctx) (TreeScan.push (op.answer k reg w) xs)
    (TreeScan.push (op.proofTree k reg w) cs) op.offered (Decode.branch pc x w ctx xs cs log shelf)

def beginAt (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a u : Term n) :=
  let t := snd (snd u)
  start op k (register k init rest fallback a (fst u)) (fst u) (fst (snd u))
    (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))


theorem beginSubst (σ : Fin n → Term m₀) (op : Op) (k : Nat) (init : Program 1)
    (rest fallback : Program 3) (a u : Term n) :
    (op.beginAt k init rest fallback a u).subst σ =
      op.beginAt k init rest fallback (a.subst σ) (u.subst σ) := by
  simp only [beginAt,start,Left.Register.pack,proofSubst,offered,Depth.Row.supply,
    answer,Depth.Bank.argument,Depth.Bank.trace,Depth.Bank.owner,base,width,debit,chargedBody,Target.body,Target.pair,parts,companions,charge,
    Command.pointer,controls,Generate.decode,
    height,Paste.rowLevel,Facts.level,Library.Partial.Walk.code,Env.nums,point,Facts.pt,Env.get,
    Env.obj,token,Multi.row,Multi.triple,BankTrace.Span.below,evidencePair,val,plus,joinCode,
    tagTerm,register,Batch.Mixed.reg,Replay.inputSubst,Prefix.tags,Prefix.table,RowBatch.blanks,
    Labels.blanks,Decode.branch,tagged,TreeScan.push,Replay.headPair,Replay.books,Replay.inputs,
    Replay.evidence,Replay.data,pair,fst,snd,tl,hd,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,numberSubst]

def nextState (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Branch.restart k a (ServiceLoop.loop k init (tickets (chain k rest)) fallback a
    (beginAt op k init rest fallback a u) j)

def program (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (nextState op k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program op k init rest fallback) a j u)
      (nextState op k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (nextState op k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold nextState at h
  simp only [Branch.restartSubst,ServiceLoop.loop,pair,Term.subst_binary,beginSubst] at h
  exact h



end Op
end SupplyRow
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
