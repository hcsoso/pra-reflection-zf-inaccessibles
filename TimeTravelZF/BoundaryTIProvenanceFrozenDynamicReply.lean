import TimeTravelZF.BoundaryTIProvenanceFrozenDynamicCert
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
namespace DynamicNumber
open Ledger
open Path.Retain
variable {term₀ : Aux.Num}

open TimeTravelZF.Inaccessible.Induction.Transfer (Literal.read Specialize.saved Specialize.savedSubst Specialize.formulaSubst)
open TimeTravelZF.Inaccessible.Induction.Transfer

theorem substTree {m : Nat} (σ : Fin n → Term m) (ps : List (Term n)) (d : Nat)
    (A : Aux.F) (v x c : Term n) :
    (DynamicLift.rebuild ps d A v x c).subst σ =
      DynamicLift.rebuild (ps.map (Term.subst σ)) d A (v.subst σ) (x.subst σ) (c.subst σ) := by
  induction A generalizing d v x c <;>
    simp only [DynamicLift.rebuild,TreeScan.node,Cert.header,Cert.pointer,Cert.details,
      Specialize.formulaSubst,Env.extended,hd,tl,lhs,rhs,snd,pair,Term.subst_zero,Term.subst_binary,
      Term.subst_unary, *]

def request (A : Aux.F) (m j : Nat) (pc x w ctx xs cs log shelf : Term n) :=
  let args₀ := Specialize.saved m j x
  Synthesis.request (items A args₀ ctx) (proofs A args₀ (Literal.read x) w ctx xs cs)
    (goal A args₀) log shelf (Decode.branch pc x w ctx xs cs log shelf)

def layout (A : Aux.F) (m j : Nat) : Term 11 :=
  request A m j (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)

def replyCode (A : Aux.F) (m j : Nat) := Response.compile (layout A m j)

theorem inst (A : Aux.F) (m j : Nat) (g v reg pc x w ctx xs cs log shelf : Term n) :
    (layout A m j).subst (Response.inputs g v reg pc x w ctx xs cs log shelf) =
      request A m j pc x w ctx xs cs log shelf := by
  simp only [layout,request,Service.Least.Output.substRequest,items,proofs,cert,body,
    goal,value,subject,TreeScan.node,Cert.header,substTree,Specialize.formulaSubst,
    List.map_cons,Specialize.savedSubst,Literal.read,TreeScan.argument,TreeScan.instr,TreeScan.fields,hd,tl,
    Decode.branch,tagged,Env.extended,Inputs.pick,Exit.pos,Env.get,tagTerm,TreeScan.push,
    pair,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.numeral,
    Term.subst,Response.inputs]
  all_goals rfl

def replyEq (A : Aux.F) (m j : Nat) (i v g reg pc x w ctx xs cs log shelf : Term n) :
    let q := Decode.branch pc x w ctx xs cs log shelf
    Proof Δ (.eq (.ternary (replyCode A m j) (pair i reg) (pair v q) g)
      (request A m j pc x w ctx xs cs log shelf)) := by
  have e := Response.read (Δ := Δ) (layout A m j) i v g reg pc x w ctx xs cs log shelf
  rw [inst] at e
  exact e

def start (A : Aux.F) (m j : Nat) (i tape pc x log labels w shelf ctx xs cs : Term n) :=
  let args₀ := Specialize.saved m j x
  let t := Literal.read x
  Left.Register.pack (.unary .succ i) log (padLabels labels 2) (padLabels tape 2) w shelf
    (items A args₀ ctx) (replies A args₀ t w ctx xs) (proofs A args₀ t w ctx xs cs)
    (goal A args₀) (Decode.branch pc x w ctx xs cs log shelf)

def beginAt (A : Aux.F) (m j : Nat) (u : Term n) :=
  let t := snd (snd u)
  start A m j (fst u) (fst (snd u)) (fst (Replay.headPair t)) (snd (Replay.headPair t))
    (fst (Replay.books t)) (fst t) (fst (Replay.data t)) (snd (Replay.books t))
    (fst (Replay.inputs t)) (snd (Replay.inputs t)) (fst (Replay.evidence t))

end DynamicNumber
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
