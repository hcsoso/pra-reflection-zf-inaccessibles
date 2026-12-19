import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetReduction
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

namespace Loaded
/-- The five fields are terms in the initial input. They are evaluated
before execution, so no later policy state can be used as an oracle. -/
structure Image where
  ctx : Term 1
  xs : Term 1
  cs : Term 1
  log : Term 1
  shelf : Term 1

def read (g : Term n) (x : Term 1) := x.subst (Fin.cases g Fin.elim0)

def word (k : Nat) (im : Image) :=
  Decode.branch .zero (SourceBudget.tree k (snd (snd (.var 0)))) Reindex.emptyFrame
    im.ctx im.xs im.cs im.log im.shelf

def seed (k : Nat) (im : Image) := Schedule.selectCode.apply₁ (Test.term (word k im))
def initAt (k : Nat) (im : Image) :=
  Prepare.router.apply₃ (.proj 0) (Generate.beginCode k) (seed k im)

def initial (k : Nat) (im : Image) (a : Term n) :=
  let g := SourceBudget.input k a
  Decode.branch .zero (SourceBudget.tree k a) Reindex.emptyFrame
    (read g im.ctx) (read g im.xs) (read g im.cs) (read g im.log) (read g im.shelf)

def seedEq (k : Nat) (im : Image) (a : Term n) :
    Proof Δ (.eq (.unary (seed k im) (SourceBudget.input k a))
      (.unary Schedule.selectCode (initial k im a))) := by
  let g := SourceBudget.input k a
  let σ : Fin 1 → Term n := Fin.cases g Fin.elim0
  have h := Test.termEq (Δ := Δ) σ (word k im)
  simp only [word,Decode.branch,tagged,SourceBudget.tree,Reindex.emptyFrame,Env.packed,
    pair,snd,Term.numeral,Term.subst_zero,Term.subst_binary,Term.subst_unary,Term.subst] at h
  have data := (readRoot (Δ := Δ) k (.unary (SourceBudget.fuel k) a) a).data
  have move := mapTwo .pairCode (Proof.refl (Term.zero (n := n))) (mapOne (SourceBudget.program k) data)
  exact unaryComp Schedule.selectCode (Test.term (word k im)) σ (h.eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode move (.refl _))))

def initialQueue (k : Nat) (im : Image) (rest decide : Program 3) (a : Term n) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k (initAt k im) rest decide
    Proof Δ (.eq (Block.queued k (initAt k im) rest decide g .zero)
      (.ternary Prepare.router g (Batch.Mixed.reg k pol g .zero)
        (.unary Schedule.selectCode (initial k im a)))) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k (initAt k im) rest decide
  let σ : Fin 1 → Term n := Fin.cases g Fin.elim0
  have start := Controller.start (Δ := Δ) k (initAt k im) (Block.tickets k rest) (Block.updatesAt decide) g
  have reg := recBase (Δ := Δ) g (Generate.beginCode k) (Batch.Mixed.tick k pol)
  exact (rightField start).eqTrans (ternaryComp Prepare.router (.proj 0) (Generate.beginCode k)
    (seed k im) σ (.equation (.proj 0 σ)) reg.symmEq (seedEq k im a))


end Loaded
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
