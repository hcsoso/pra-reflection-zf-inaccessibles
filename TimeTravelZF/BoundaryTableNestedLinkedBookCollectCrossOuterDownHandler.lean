import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterDownActions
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
namespace DownLeaf
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)
open Theory.Compile.TowerReplay (rules)
open Path.Retain
namespace Op

def request (op : Op) (pc x w ctx xs cs log shelf : Term n) :=
  Synthesis.request (TreeScan.push (offered op) ctx) (TreeScan.push (dest op w ctx xs) cs)
    (offered op) log shelf (Decode.branch pc x w ctx xs cs log shelf)

def layout (op : Op) : Term 11 :=
  request op (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)

def replyCode (op : Op) := Response.compile (layout op)

theorem inst (op : Op) (g v reg pc x w ctx xs cs log shelf : Term n) :
    (layout op).subst (Response.inputs g v reg pc x w ctx xs cs log shelf) =
      request op pc x w ctx xs cs log shelf := by
  cases op <;> simp only [layout,request,Service.Least.Output.substRequest,offered,dest,Depth.atom,Depth.pairProof,Depth.Row.downTree,
    Depth.Row.bankTree,Depth.Row.atZero,Depth.Row.var0,Depth.Row.below,Depth.Row.chain,Depth.Row.tail,
    Depth.Row.level,size,payload,Env.extended,evidencePair,val,tl,Inputs.pick,Exit.pos,Env.get,TreeScan.node,Cert.header,Decode.branch,tagged,
    tagTerm,TreeScan.push,joinCode,pair,Term.subst_unary,Term.subst_binary,Term.subst_zero,
    numberSubst,Term.subst,Response.inputs]
  all_goals rfl

def replyEq (op : Op) (i v g reg pc x w ctx xs cs log shelf : Term n) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (replyCode op) (pair i reg) (pair v q) g)
      (request op pc x w ctx xs cs log shelf)) := by
  have e := Response.read (Δ := Δ) (layout op) i v g reg pc x w ctx xs cs log shelf
  rw [inst] at e
  exact e

def start (op : Op) (i tape pc x log labels w shelf ctx xs cs : Term n) :=
  Left.Register.pack (.unary .succ i) log (padLabels labels 2) (padLabels tape 2) w shelf
    (TreeScan.push (offered op) ctx) (TreeScan.push (answer ctx xs op) xs)
    (TreeScan.push (dest op w ctx xs) cs) (offered op) (Decode.branch pc x w ctx xs cs log shelf)

def beginAt (op : Op) (u : Term n) :=
  let t := snd (snd u)
  start op (fst u) (fst (snd u)) (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))


theorem beginSubst {m : Nat} (σ : Fin n → Term m) (op : Op) (u : Term n) :
    (beginAt op u).subst σ = beginAt op (u.subst σ) := by
  cases op <;> simp only [beginAt,start,Left.Register.pack,offered,answer,dest,Depth.atom,Depth.pairProof,Depth.Row.downTree,
    Depth.Row.bankTree,Depth.Row.atZero,Depth.Row.var0,Depth.Row.below,Depth.Row.chain,Depth.Row.tail,
    Depth.Row.level,size,bankValue,downValue,payload,Env.extended,evidencePair,val,tl,Inputs.pick,Exit.pos,Env.get,TreeScan.node,Cert.header,Decode.branch,tagged,tagTerm,TreeScan.push,
    Replay.headPair,Replay.books,Replay.inputs,Replay.evidence,Replay.data,padLabels,Travel.snoc,
    joinCode,pair,fst,snd,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

def result (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :=
  Branch.restart k a (ServiceLoop.loop k init (Forward.tickets (chain rest)) fallback a (beginAt op u) j)

def program (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (result op k init rest fallback (.var 0) (.var 1) (.var 2))

def equation (op : Op) (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (program op k init rest fallback) a j u)
      (result op k init rest fallback a j u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (result op k init rest fallback (.var 0) (.var 1) (.var 2))
  unfold result at h
  simp only [Branch.restartSubst,ServiceLoop.loop,pair,Term.subst_binary,beginSubst] at h
  exact h




variable {op : Op} {o m : Nat}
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

def handler (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (ok : (op.tree).check o m Γ = true) : Menu.Entry k init (chain rest) scanner where
  key := op.siteKey Γ
  reply := op.replyCode
  shadow := op.program k init rest
  correct := by
    intro m₀ Ξ fallback a table j u old no hit route
    have data := (detect op Γ (Read.subject u) (Read.context u)).take
      ((Menu.gateEq _ _).symmEq.eqTrans hit)
    have same := (Proof.conjRight data).symmEq
    have sent : Proof Ξ (strong k init (Forward.tickets (chain rest)) fallback scanner a table
        (beginAt op u)) := by
      refine ApplyNumber.afterPair (.conjLeft old) (.conjRight old)
        (draw data (.conjLeft old)) (denies ok same) ?_ ?_ ?_
      · intro i v g reg
        exact (route i v g reg).eqTrans (replyEq op i v g reg _ _ _ _ _ _ _ _)
      · intro N p b rows
        exact supply ok same rows
      · intro N p b _ valid
        exact mobile op valid
    exact transport (equation op k init rest fallback a j u)
      (ApplyNumber.finish sent (leftField (leftField (Proof.refl _))) no)

def recognized (ok : (op.tree).check o m Γ = true)
    (site : Proof Δ (op.test Γ (Read.subject u) (Read.context u))) :
    Proof Δ (enabledAt (Menu.gate (handler k init rest scanner ok).key) u) :=
  (Menu.gateEq _ _).eqTrans ((detect op Γ _ _).give site)

end Op

end DownLeaf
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
