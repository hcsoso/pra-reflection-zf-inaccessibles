import TimeTravelZF.CertificateSessionSetBookLaw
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


namespace SetBook
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt


def full (k : Nat) (q log shelf labels : Term n) :=
  Formula.conj (.eq (size shelf) (size log)) (after k q log shelf labels)

def extend (N p b pc f w : Term n)
    (old : Proof Δ (full k q log shelf labels)) :
    Proof Δ (full k q (nextLog k N log f p b pc w) (Travel.snoc shelf .zero) labels) := by
  have len := Proof.conjLeft old
  have e := (Travel.Birth.length shelf .zero).eqTrans (mapOne .succ len)
  exact .conjIntro (e.eqTrans (Travel.Birth.length _ _).symmEq)
    (.conjIntro (.conjLeft (.conjRight old)) (Book.addService N f p b pc w len
      (.conjRight (.conjRight old))))

def addLaw (k : Nat) (σ : Fin 10 → Term n) :=
  let q := σ 0
  let log := σ 1
  let shelf := σ 2
  let labels := σ 3
  let N := σ 4
  let p := σ 5
  let b := σ 6
  let pc := σ 7
  let f := σ 8
  let w := σ 9
  Formula.imp (full k q log shelf labels)
    (full k q (nextLog k N log f p b pc w) (Travel.snoc shelf .zero) labels)

def addProof (k : Nat) (σ : Fin 10 → Term n) : Proof [] (addLaw k σ) :=
  .impIntro (extend _ _ _ _ _ _ (.logical (.premise .zero)))

set_option linter.unusedSimpArgs false in
theorem addLawSub (σ : Fin 10 → Term n) : (addLaw k Term.var).subst σ = addLaw k σ := by
  simp only [addLaw,full,after,Formula.subst,Term.subst]
  (subst_formulas Book.holds)
  all_goals simp only [Travel.mapped,Annotation.counter,Annotation.left,Birth.roof,Prefix.Check.body,Prefix.Check.entries,sourceF,Links.context,address,Path.pack,Path.run,Path.runAt,Path.addr,Path.radius,Path.limit,Travel.snoc,TreeScan.push,nextLog,specialNote,specialRef,triggerFrame,Env.saved,header,
    Generate.decode,width,debit,Travel.size,Env.obj,Env.nums,Env.get,Env.packed,
    Annotation.deps,Links.target,Links.ref,Annotation.encode,OrdinaryCall.append,
    tagTerm,Grid.indices,Merge.translated,Merge.count,Series.handle,Series.body,Series.logAt,time,
    Links.number,Links.children,Links.notes,Annotation.page,Inputs.Archive.Ledger.entry,
    Series.stage,Annotation.frame,Links.record,plus,Links.fixedPart,
    Links.site,Annotation.origin,Annotation.pivot,joinCode,
    parts,controls,Series.flag,afterBirth,enlarged,Permanent.glue,
    Permanent.arrows,roofLabel,savedPage,chargedBody,Target.body,Target.pair,companions,Command.charge,
    Command.pointer,Travel.pair,fst,snd,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst,History.numberSubst]
  all_goals rfl

def addAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (addLaw k Term.var) < S.arity)
    (σ : Fin 10 → Term n) : Procedure S Δ (addLaw k σ) := by
  rw [← addLawSub]
  exact .fixed σ (addProof _ _) bound

end SetBook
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