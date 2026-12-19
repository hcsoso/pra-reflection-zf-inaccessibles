import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGapDraw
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
namespace GapLeaf
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)
open Theory.Compile.TowerReplay (rules)
open Path.Retain

namespace Op

def choose (op : Op) (w l r : Term n) :=
  Path.pick (Commute.delta (input w op) .zero) l r

def select {op : Op} {yes : Bool} (h : Proof Δ (op.branch w yes)) (f : Bool → Term n) :
    Proof Δ (.eq (op.choose w (f true) (f false)) (f yes)) := by
  cases yes
  · exact Path.no h _ _
  · exact Path.yes h _ _

def request (op : Op) (pc x w ctx xs cs log shelf : Term n) (yes : Bool) :=
  Synthesis.request (TreeScan.push (offered op yes) ctx) (TreeScan.push (cert w op yes) cs)
    (offered op yes) log shelf (Decode.branch pc x w ctx xs cs log shelf)

def send (op : Op) (pc x w ctx xs cs log shelf : Term n) :=
  let r := request op pc x w ctx xs cs log shelf
  choose op w (r true) (r false)

def layout (op : Op) : Term 11 :=
  send op (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)

def replyCode (op : Op) := Response.compile (layout op)

variable {m : Nat}
theorem offeredSubst (σ : Fin n → Term m) (op : Op) (yes : Bool) :
    (offered op yes).subst σ = offered op yes := by
  cases op <;> cases yes <;> simp only [offered,Calc.zeroTest,gapPair,predPair,Calc.nextVar0,
    tagTerm,joinCode,pair,val,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem answerSubst (σ : Fin n → Term m) (op : Op) (w : Term n) (yes : Bool) :
    (answer w op yes).subst σ = answer (w.subst σ) op yes := by
  cases op <;> cases yes <;> simp only [answer,Calc.witness,Calc.unit,Calc.predValue,Calc.difference,
    tagTerm,pair,val,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem certSubst (σ : Fin n → Term m) (op : Op) (w : Term n) (yes : Bool) :
    (cert w op yes).subst σ = cert (w.subst σ) op yes := by
  cases op <;> cases yes <;> simp only [cert,Calc.tree,Calc.witness,Calc.unit,Calc.predValue,
    Calc.difference,gapPair,predPair,Calc.nextVar0,Depth.atom,TreeScan.node,Cert.header,Env.extended,
    tagTerm,joinCode,pair,val,Term.subst_unary,Term.subst_binary,Term.subst_zero,
    numberSubst,offeredSubst]

theorem chooseSubst (σ : Fin n → Term m) (op : Op) (w l r : Term n) :
    (choose op w l r).subst σ = choose op (w.subst σ) (l.subst σ) (r.subst σ) := by
  cases op <;> simp only [choose,Path.pick,Commute.delta,input,Truth.value,val,Term.subst_ternary,
    Term.subst_binary,Term.subst_zero]

theorem inst (op : Op) (g v reg pc x w ctx xs cs log shelf : Term n) :
    (layout op).subst (Response.inputs g v reg pc x w ctx xs cs log shelf) =
      send op pc x w ctx xs cs log shelf := by
  simp only [layout,send,chooseSubst,request,Service.Least.Output.substRequest,offeredSubst,
    certSubst,Decode.branch,tagged,TreeScan.push,pair,Term.subst_unary,Term.subst_binary,
    numberSubst,Term.subst,Response.inputs]
  all_goals rfl

def replyEq {op : Op} {yes : Bool} (h : Proof Δ (op.branch w yes))
    (i v g reg pc x ctx xs cs log shelf : Term n) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (replyCode op) (pair i reg) (pair v q) g)
      (request op pc x w ctx xs cs log shelf yes)) := by
  have e := Response.read (Δ := Δ) (layout op) i v g reg pc x w ctx xs cs log shelf
  rw [inst] at e
  exact e.eqTrans (select h (request op pc x w ctx xs cs log shelf))

def start (op : Op) (i tape pc x log labels w shelf ctx xs cs : Term n) (yes : Bool) :=
  Left.Register.pack (.unary .succ i) log (padLabels labels 2) (padLabels tape 2) w shelf
    (TreeScan.push (offered op yes) ctx) (TreeScan.push (answer w op yes) xs)
    (TreeScan.push (cert w op yes) cs) (offered op yes) (Decode.branch pc x w ctx xs cs log shelf)

def beginAt (op : Op) (u : Term n) :=
  let t := snd (snd u)
  start op (fst u) (fst (snd u)) (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))

theorem beginSubst (σ : Fin n → Term m) (op : Op) (u : Term n) (yes : Bool) :
    (beginAt op u yes).subst σ = beginAt op (u.subst σ) yes := by
  simp only [beginAt,start,Left.Register.pack,offeredSubst,answerSubst,certSubst,
    Decode.branch,tagged,TreeScan.push,Replay.headPair,Replay.books,Replay.inputs,Replay.evidence,
    Replay.data,padLabels,Travel.snoc,pair,fst,snd,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]
end Op

end GapLeaf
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
