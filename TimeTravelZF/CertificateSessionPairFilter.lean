import TimeTravelZF.CertificateSessionPulseArchive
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
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220


namespace PairFilter
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000
def retained (k : Nat) (N p b labels log : Term n) :=
  SetLog.valid N (snapshot k p b) labels log

def changeLog (B : Term n) (eq : Proof Δ (.eq q p))
    (old : Proof Δ (retained k N p b labels log)) :
    Proof Δ (retained k N q B labels log) := by
  have pages : Proof Δ (.eq (fst (snapshot k q B)) (fst (snapshot k p b))) :=
    (pairFields.left _ _).eqTrans ((mapTwo (Lists.transform (pageReader k)) eq (.refl .zero)).eqTrans
      (pairFields.left _ _).symmEq)
  exact .conjIntro
    ((mapTwo (Inputs.check (Entries.step (SetLog.filter Support.Check.inspect))) (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) pages))).eqTrans
        (.conjLeft old)) (.conjRight old)


def addPage (B : Term n) (old : Proof Δ (retained k N p b labels log)) :
    Proof Δ (retained k N (savedPage p b) B labels log) :=
  SetLog.advance (fun hit => Preserve.oldPage B hit) (fun hit => hit) old

def carry (eq : Proof Δ (.eq (Generate.decode s).log
      (Insertion.roofs k (header g) (Generate.decode v)).log))
    (old : Proof Δ (retained k N (Generate.decode v).log (Generate.decode v).board labels log)) :
    Proof Δ (retained k N (Generate.decode s).log (Generate.decode s).board (padLabels labels 2) log) := by
  let src := Generate.decode v
  let b := debit src.board
  let u := Series.body k (header g).budget src.log b .zero 1
  have ext : Proof Δ (retained k N src.log src.board (padLabels labels 2) log) :=
    SetLog.advance (fun h => h) (fun hit => padKeep 2 hit) old
  have first := addPage u (changeLog b (.refl src.log) ext)
  exact changeLog _ eq (addPage u first)

def law (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let src := Generate.decode (σ 1)
  let dst := Generate.decode (σ 2)
  let labels := σ 3
  let log := σ 4
  let N := (header g).budget
  Formula.imp (.eq dst.log (Insertion.roofs k (header g) src).log)
    (.imp (retained k N src.log src.board labels log)
      (retained k N dst.log dst.board (padLabels labels 2) log))

def proof (k : Nat) : Proof [] (law k Term.var) :=
  .impIntro (.impIntro (carry (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 5 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,Term.subst]
  (subst_formulas retained SetLog.valid)
  all_goals simp only [padLabels,Travel.snoc,TreeScan.push,Travel.size,Generate.decode,
    History.header,fst,snd,Insertion.roofs,History.pairRow,History.seriesSubst,chargedBody,
    Target.body,Target.pair,parts,charge,Command.pointer,companions,controls,Travel.pair,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 5 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound

end PairFilter
end Permit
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
