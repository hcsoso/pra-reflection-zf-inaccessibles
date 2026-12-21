import TimeTravelZF.CertificateSessionSetReceiverLive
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

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace SetWrite
open Travel.Agreement.Occurrence
set_option maxHeartbeats 650000

open Transfer Transfer.Dest
open Cert.Vault.Special.Mixed (item selectLive selectZero)


open Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Induction.Provenance renaming prior → admittedAt
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode (baseline)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode.Screen (catalog extraRow)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming legacy → oldRoute, choice → rowChoice, previous → oldPrevious, direct → oldDirect
set_option maxHeartbeats 3000000

def serviceTag (hit : Proof Δ (Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode.tag
    (Links.target t r))) : Proof Δ (.eq (Service.mode t) (.numeral 2)) := by
  have e := Proof.conjLeft (Store.fieldsAt (Δ := Δ) (.refl (Links.target t r)))
  have kind := (mapOne .leftCode e.symmEq).eqTrans hit
  have base : Proof Δ (.eq (Travel.pair .zero .zero) .zero) :=
    (PairRange.low (withinSelf .zero)).eqTrans
      ((addZero _).eqTrans ((addZero _).eqTrans (mulZero _)))
  have a := (PairRange.diagonal (Δ := Δ) .zero).eqTrans (mapOne .succ base)
  have head := (mapOne .pred kind).eqTrans ((predSucc .one).eqTrans a.symmEq)
  exact (Service.small (t := t) ((mapOne .leftCode head).eqTrans (pairFields.left _ _))).eqTrans kind

def conditions (k : Nat) (t r : Term n) :=
  let z := Links.target t r
  Formula.conj (.eq (Annotation.left t) .zero)
    (.conj (Inaccessible.Induction.Provenance.Frozen.late z).neg (.conj (catalog z).neg (admittedAt (legacyGate baseline k) z)))

def early {j : Nat} (small : j ≤ 10) (ne : j ≠ 2)
    (mode : Proof Δ (.eq (Service.mode t) (.numeral j)))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (prior : Proof Δ (admittedAt (legacyGate baseline k) (Links.target t r))) :
    Proof Δ (conditions k t r) := by
  refine .conjIntro zero (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) prior))
  · exact Inaccessible.Induction.Provenance.Frozen.low small (replaceBound (PRA.under _ mode) (.refl _)
      (Inaccessible.Induction.Provenance.Frozen.highMode (.logical (.premise .zero))))
  · exact .impElim (Travel.Anchor.distinct j 2 ne) ((PRA.under _ mode.symmEq).eqTrans
      (serviceTag (.conjLeft (.logical (.premise .zero)))))

def admitSet (k : Nat) (j v pc u : Term n)
    (paid : Proof Δ (Internal.lower (Travel.credit v) (required f)))
    (ok : Proof Δ (Support.Check.Scope.shape w))
    (nz : Proof Δ (nonzeroTerm (fst w))) :
    Proof Δ (Entries.valid (Dest.inspect (legacyGate baseline k)) .zero
      (item i f j v pc .zero w u .zero .zero .zero .zero)) := by
  rw [← Support.Check.Scope.substTest] at ok
  have gate := (Support.Check.Scope.equation (Δ := Δ) i f j v pc .zero w u
    .zero .zero .zero .zero).eqTrans ((Inputs.Test.correct _ Support.Check.Scope.basic).give ok)
  have pass := SetLog.pass Seal.Regular.Gate.code gate
  have all := Minimum.Gate.fallbackPass [] pass
  have test := (fundingTest _ i f j v pc .zero w u .zero .zero .zero .zero).intro paid all
  exact (Dest.checkEq _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((selectZero _ _ (.refl .zero)).eqTrans ((selectLive _ _ nz).eqTrans (oldPrevious baseline k test)))

def registerSet {j : Nat} (small : j ≤ 10) (ne : j ≠ 2) (pc f : Term n)
    (mode : Proof Δ (.eq (Service.mode (specialNote k N src₀.log (debit src₀.board) pc w)) (.numeral j)))
    (old : Proof Δ (PairFilter.retained k N src₀.log src₀.board labels log))
    (ok : Proof Δ (Support.Check.condition N (fst (snapshot k src₀.log src₀.board))
      (Pages.page k N src₀) .zero w))
    (origin : Proof Δ (Support.Check.Origin.check N labels f .zero w .zero .zero .zero .zero))
    (shape : Proof Δ (Support.Check.Scope.shape w))
    (nz : Proof Δ (nonzeroTerm (fst w))) :
    Proof Δ (.conj (conditions k (specialNote k N src₀.log (debit src₀.board) pc w) (specialRef log f))
      (PairFilter.retained k N src₀.log src₀.board labels (nextLog k N log f src₀.log (debit src₀.board) pc w))) := by
  let p := src₀.log
  let b := debit src₀.board
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let a := Birth.roof (time k N p b .zero 0) N (Term.unary Lists.indices x)
  let d := Birth.roof (time k N p b .zero 1) N (Term.unary Lists.indices z)
  let u := Pages.page k N src₀
  have e := Mixed.freshTarget (Δ := Δ) log f x z x a d u a pc w
  have budget := Proof.conjLeft (Proof.conjRight (Proof.impElim origin (.refl .zero)))
  have paid := replaceBound (creditEq (time k N p b .zero 0) N (Term.unary Lists.indices x)).symmEq (.refl _) budget
  have gate := admitSet (i := size log) k x a pc u paid shape nz
  let t := specialNote k N p b pc w
  have start := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))
  have tail := Annotation.tail (Annotation.tail (Annotation.tail start))
  have frame := Annotation.tail (Annotation.tail (Annotation.tail tail))
  exact .conjIntro
    (early small ne mode (Annotation.head frame)
      ((mapTwo (Dest.inspect (legacyGate baseline k)) e (.refl _)).eqTrans gate))
    (.conjIntro
      (Entries.append (.conjLeft old) (SetLog.admit
        ((mapTwo Support.Check.inspect e (.refl _)).eqTrans (Support.Check.encode _ _ _ _ _ _ _ _ _ ok))))
      (Entries.append (.conjRight old) (SetLog.admit
        ((mapTwo Support.Check.Origin.inspect e (.refl _)).eqTrans
          (Support.Check.Origin.encode _ _ _ _ _ origin)))))


end SetWrite

end Reentry
end Shared
end Collect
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