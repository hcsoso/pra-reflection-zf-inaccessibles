import TimeTravelZF.CertificateSessionRoofReturn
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

open Transfer.Dest (pushService)
open TreeScan.ClosedUse (form)


namespace CallbackWrite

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


open Shared.Reentry.SetWrite renaming conditions → gateConditions, early → earlyCallback
set_option maxHeartbeats 5000000

def callbackRecord (q : Callback) (k : Nat) (N x z u a d log y : Term n) :=
  gateConditions k (stamp (q.index+1) k N x z u a d y)
    (reference log (form q.source) .zero .zero .zero)

def price (q : Callback) (N : Term n) :=
  Internal.lower N (required (form q.source))

def add (q : Callback) (x z u a d y : Term n)
    (paid : Proof Δ (price q N))
    (old : Proof Δ (PairFilter.retained k N p b labels log)) :
    Proof Δ (.conj (callbackRecord q k N x z u a d log y)
      (PairFilter.retained k N p b labels (q.logAt k N x z u a d log y))) := by
  let t := stamp (q.index+1) k N x z u a d y
  let r := reference log (form q.source) .zero .zero .zero
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))))
  have counter₀ := Annotation.tail pivot
  have left := Annotation.tail counter₀
  have env := Annotation.tail left
  have fr := Annotation.head env
  have tag := (mapOne .leftCode fr).eqTrans (pairFields.left _ _)
  have src := sourceEq (Δ := Δ) log (form q.source) .zero .zero .zero
  have data := Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r))
  have rest := Annotation.tail data
  have pass : Proof Δ (later t r) :=
    .conjIntro (tagChoice q tag src) (.conjIntro (Annotation.head counter₀)
      (.conjIntro (Annotation.head data) (.conjIntro (Annotation.tail env)
        (.conjIntro (Annotation.head rest) (Annotation.tail rest)))))
  have cred := (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode
    (Annotation.head pivot)))).eqTrans (Opening.Birth.creditEq _ _ _)
  have cost := replaceBound cred.symmEq (mapOne .succ (mapOne gradeCode src.symmEq)) paid
  refine .conjIntro ?_ (SetLog.skip old (Permit.skip q.large tag r))
  have live := liveEq tag.symmEq (nodeLive _ _)
  have gate := oldDirect baseline
    ((fundingTest _ (Links.number r) (sourceF r) (Annotation.origin t) (Annotation.pivot t)
      (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t)
      (Links.context r) (Annotation.deps t) (Links.notes r) (children r)).intro
      cost (grantLater k _ _ _ _ _ pass))
  exact earlyCallback (j := q.index+1) (by cases q <;> decide) (by cases q <;> decide)
    (modeOf q.index k N x z u a d y) (Annotation.head left)
    ((Dest.checkEq _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      ((selectZero _ _ (Annotation.head left)).eqTrans ((selectLive _ _ live).eqTrans gate)))

def law (q : Callback) (k : Nat) (σ : Fin 11 → Term n) :=
  let N := σ 0
  let log := σ 1
  let p := σ 2
  let b := σ 3
  let labels := σ 4
  let x := σ 5
  let z := σ 6
  let u := σ 7
  let a := σ 8
  let d := σ 9
  let y := σ 10
  Formula.imp (price q N) (.imp (PairFilter.retained k N p b labels log)
    (.conj (callbackRecord q k N x z u a d log y)
      (PairFilter.retained k N p b labels (q.logAt k N x z u a d log y))))

def proof (q : Callback) (k : Nat) : Proof [] (law q k Term.var) :=
  .impIntro (.impIntro (add q _ _ _ _ _ _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

set_option linter.unusedSimpArgs false in
theorem lawSub (q : Callback) (σ : Fin 11 → Term n) :
    (law q k Term.var).subst σ = law q k σ := by
  simp only [law,callbackRecord,price,gateConditions,Formula.neg,Formula.subst,Term.subst]
  (subst_formulas Internal.lower PairFilter.retained SetLog.valid
    Inaccessible.Induction.Provenance.Frozen.late Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode.Screen.catalog
    Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode.tag Inaccessible.Induction.Provenance.prior)
  all_goals simp only [Inaccessible.Induction.Provenance.key,Store.frameOf,
    Travel.size,Travel.pair,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst,History.numberSubst,required,form,
    Callback.logAt,logged,Loaded.stamp,field,Service.Least.Initial.memo,Service.Least.Initial.newLog,
    reference,TreeScan.push,Grid.indices,hd,tl,tagTerm,Formula.subst,
    parts,controls,Travel.mapped,width,snapshot,Env.nums,Env.obj,Links.target,Links.fixedPart,Links.record,Links.site,
    Links.number,Links.context,Links.notes,Links.children,Ledger.entry,
    Annotation.frame,Annotation.deps,Annotation.pivot,Annotation.page,Annotation.left,Annotation.origin,
    Annotation.counter,sourceF,Links.shape,Birth.roof,Prefix.Check.body,Prefix.Check.entries,
    Travel.snoc,Env.packed,Links.ref,Annotation.encode,OrdinaryCall.append]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2} {q : Callback}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law q k Term.var) < S.arity)
    (σ : Fin 11 → Term n) : Procedure S Δ (law q k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end CallbackWrite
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