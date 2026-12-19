import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGraphSourceRules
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
namespace Direct
open Separate.Leaf (transKeys edgeKeys)
namespace Rule


def request (op : Rule) (pc x w ctx xs cs log shelf : Term n) :=
  Synthesis.request (TreeScan.push (offered op x) ctx) (TreeScan.push (dest op x w) cs)
    (offered op x) log shelf (Decode.branch pc x w ctx xs cs log shelf)

def layout (op : Rule) : Term 11 :=
  request op (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)

def replyCode (op : Rule) := Response.compile (layout op)

theorem inst (op : Rule) (g v reg pc x w ctx xs cs log shelf : Term n) :
    (layout op).subst (Response.inputs g v reg pc x w ctx xs cs log shelf) =
      request op pc x w ctx xs cs log shelf := by
  cases op <;> simp only [layout,request,Service.Least.Output.substRequest,offered,target,TreeScan.argument,TreeScan.instr,TreeScan.fields,hd,tl,dest,Depth.atom,
    Cert.Vault.pathArg,TreeScan.node,Cert.header,Decode.branch,tagged,
    tagTerm,TreeScan.push,joinCode,pair,fst,snd,Term.subst_unary,Term.subst_binary,Term.subst_zero,
    numberSubst,Term.subst,Response.inputs]
  all_goals rfl

def replyEq (op : Rule) (i v g reg pc x w ctx xs cs log shelf : Term n) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (replyCode op) (pair i reg) (pair v q) g)
      (request op pc x w ctx xs cs log shelf)) := by
  have e := Response.read (Δ := Δ) (layout op) i v g reg pc x w ctx xs cs log shelf
  rw [inst] at e
  exact e

def start (op : Rule) (i tape pc x log labels w shelf ctx xs cs : Term n) :=
  Left.Register.pack (.unary .succ i) log (padLabels labels 2) (padLabels tape 2) w shelf
    (TreeScan.push (offered op x) ctx) (TreeScan.push Cert.Vault.pathArg xs)
    (TreeScan.push (dest op x w) cs) (offered op x) (Decode.branch pc x w ctx xs cs log shelf)

def beginAt (op : Rule) (u : Term n) :=
  let t := snd (snd u)
  start op (fst u) (fst (snd u)) (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))


theorem beginSubst {m : Nat} (σ : Fin n → Term m) (op : Rule) (u : Term n) :
    (beginAt op u).subst σ = beginAt op (u.subst σ) := by
  cases op <;> simp only [beginAt,start,Left.Register.pack,offered,target,TreeScan.argument,TreeScan.instr,TreeScan.fields,hd,tl,dest,Depth.atom,
    Cert.Vault.pathArg,TreeScan.node,Cert.header,Decode.branch,tagged,tagTerm,TreeScan.push,
    Replay.headPair,Replay.books,Replay.inputs,Replay.evidence,Replay.data,padLabels,Travel.snoc,
    joinCode,pair,fst,snd,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

def result (op : Rule) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Branch.restart k a (ServiceLoop.loop k init (Forward.tickets (extra (graph rest))) fallback a (beginAt op u) j)

def program (op : Rule) (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (result op k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (op : Rule) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program op k init rest fallback) a j u)
      (result op k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (result op k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold result at h
  simp only [Branch.restartSubst,ServiceLoop.loop,pair,Term.subst_binary,beginSubst] at h
  exact h





def handler (op : Rule) (k : Nat) (init : Program 1) (rest scanner : Program 3) :
    Menu.Entry k init (extra (graph rest)) scanner where
  key := op.siteKey
  reply := op.replyCode
  shadow := op.program k init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit route
    have data := (detect op (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    have sent : Proof Ξ (strong k init (Forward.tickets (extra (graph rest))) fallback scanner a table
        (beginAt op u)) := by
      refine GraphLeaf.afterPair (.conjLeft old) (.conjRight old)
        (draw data (.conjLeft old)) (denies data) ?_ ?_ ?_
      · intro i v g reg
        exact (route i v g reg).eqTrans (replyEq op i v g reg _ _ _ _ _ _ _ _)
      · intro N p b board _ rows
        exact supply data board rows
      · intro N p b _ _ valid
        exact protectOrder valid
    exact transport (equation op k init rest fallback a j u)
      (ApplyNumber.finish sent (leftField (leftField (Proof.refl _))) no)

def recognized (op : Rule)
    (hit : Proof Δ (ruleAt op.test Replace.scanner u)) :
    Proof Δ (enabledAt (Menu.gate (op.handler k init rest scanner).key) u) :=
  (Menu.gateEq _ _).eqTrans ((detect op _ _).give hit)

end Rule

end Direct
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
