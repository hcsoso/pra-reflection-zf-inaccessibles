import TimeTravelZF.CertificateSessionModeResidual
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


namespace FifthMode
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt


open TimeTravelZF.Inaccessible.Induction.Provenance renaming prior → admittedAt
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode (baseline)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode.Screen (catalog extraRow)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Numerical (chooseAt)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming legacy → oldRoute, choice → rowChoice, previous → oldPrevious, direct → oldDirect
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit (specialRow boundary separateInsert separateCollect)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.SetCall (excludeInsert excludeCollect)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book renaming Shapes.exclude → rejectInsert, Collection.exclude → rejectCollect

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Mode renaming tag → modeTag
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen (late signs secondGuard)
open TimeTravelZF.Inaccessible.Induction.Provenance renaming key → frameKey


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt papers clauses localData)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped waitingAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, exclude → noSpecial
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Joint renaming remaining → lowCases
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Stretch (enabled enabledSubst)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming dispatch → dispatchLow
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen (callAddress serve serveSubst)
open Support.Check (which)


/-- A catalogue address always selects the minimum branch. This is
    independent of the program used to recognize catalogue entries. -/
def modeTwo (kind : Proof Δ (.eq (fst (Annotation.frame t)) (.numeral 2))) :
    Proof Δ (.eq (Collection.Service.mode t) (.numeral 2)) := by
  have base : Proof Δ (.eq (Travel.pair .zero .zero) .zero) :=
    (PairRange.low (withinSelf .zero)).eqTrans
      ((addZero _).eqTrans ((addZero _).eqTrans (mulZero _)))
  have e := (PairRange.diagonal (Δ := Δ) .zero).eqTrans (mapOne .succ base)
  have head := (mapOne .pred kind).eqTrans ((predSucc .one).eqTrans e.symmEq)
  exact (Collection.Service.small ((mapOne .leftCode head).eqTrans (pairFields.left _ _))).eqTrans kind

def outside (zero : Proof Δ (waitingAt t)) (skip : Proof Δ (lowCases t)) :
    Proof Δ (catalog (callAddress t)).neg := by
  let A := catalog (callAddress t)
  have tag : Proof (A :: Δ) (modeTag (callAddress t)) := .conjLeft (.logical (.premise .zero))
  have frame := Proof.conjLeft (Store.fieldsAt (Proof.refl (Δ := A :: Δ) (callAddress t)))
  have kind := (mapOne .leftCode frame).symmEq.eqTrans tag
  exact .impIntro (.impElim (PRA.under _ skip.conjRight.conjRight)
    (.conjIntro (PRA.under _ zero) (modeTwo (t := note (callKey t)) kind)))

def rowsAt (k : Nat) (N table p b t : Term n) :=
  Shelf.valid k N table p b (fst (papers t)) (Travel.size (fst (papers t)))
    (fst (snd (localData t))) (fst (fst (clauses t))) (snd (fst (clauses t))) (fst (snd (clauses t)))

def denied (t : Term n) :=
  Travel.mem (fst (fst (clauses t))) (Exit.neg (fst (snd (snd (clauses t)))))

def pagesAt (k : Nat) (N p b t : Term n) :=
  SetLog.valid N (snapshot k p b) (snd (papers t)) (fst (papers t))

def support (t : Term n) :=
  Formula.imp (modeAt 3 t).neg (.imp (modeAt 4 t).neg (modeAt 5 t))

def recover (rows : Proof Δ (rowsAt k N table p b t))
    (deny : Proof Δ (denied t)) (pages : Proof Δ (pagesAt k N p b t))
    (yes : Proof Δ (serve baseline k t)) (skip : Proof Δ (lowCases t)) :
    Proof Δ (support t) := by
  have zero := Proof.conjLeft yes
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext rows deny))
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  have routes := oldRoute baseline pages hit zero (chooseAt baseline (Proof.conjRight yes) zero)
    (noSpecial k (refAt (fst (callKey t))) zero (Proof.conjLeft skip))
  have no := Proof.conjRight skip
  refine dispatchLow baseline routes ?_ ?_ ?_ ?_ ?_
  · intro h
    exact .absurd (.impElim (PRA.under _ (.conjLeft no)) (.conjIntro (PRA.under _ zero) h))
  · intro h
    exact .absurd (.impElim (PRA.under _ (.conjRight no)) (.conjIntro (PRA.under _ zero) h))
  · intro h
    exact .impIntro (.absurd (.impElim (.logical (.premise .zero))
      (PRA.under _ (.conjIntro (PRA.under _ zero) h))))
  · intro h
    exact .impIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero))
      (PRA.under _ (PRA.under _ (.conjIntro (PRA.under _ zero) h))))))
  · intro h
    exact .impIntro (.impIntro (PRA.under _ (PRA.under _ (.conjIntro (PRA.under _ zero) h))))

def law (k : Nat) (σ : Fin 5 → Term n) :=
  let t := σ 4
  Formula.imp (lowCases t) (.imp (waitingAt t) (.conj (catalog (callAddress t)).neg
    (.imp (rowsAt k (σ 0) (σ 1) (σ 2) (σ 3) t) (.imp (denied t)
      (.imp (pagesAt k (σ 0) (σ 2) (σ 3) t) (.imp (serve baseline k t) (support t)))))))

def proof (k : Nat) (σ : Fin 5 → Term n) : Proof [] (law k σ) := by
  refine .impIntro (.impIntro (.conjIntro (outside (.logical (.premise .zero)) (.logical (.premise (.succ .zero)))) ?_))
  exact .impIntro (.impIntro (.impIntro (.impIntro (recover
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)) (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))))))

theorem lowSub {l : Nat} (σ : Fin n → Term l) (t : Term n) :
    (lowCases t).subst σ = lowCases (t.subst σ) :=
  (Formula.imp.inj (show Formula.imp ((lowCases t).subst σ) .falsum =
    Formula.imp (lowCases (t.subst σ)) .falsum from enabledSubst σ t)).1

theorem waitingSub {l : Nat} (σ : Fin n → Term l) (t : Term n) :
    (waitingAt t).subst σ = waitingAt (t.subst σ) := by
  have h := modeSubst σ 2 t
  simp only [modeAt,Formula.subst] at h
  exact (Formula.conj.inj h).1

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 5 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,lowSub,waitingSub,support,modeSubst,serveSubst,Formula.neg,Formula.subst,Term.subst]
  simp only [rowsAt,denied,pagesAt,catalog,callAddress,callKey,papers,clauses,localData]
  (subst_formulas Shelf.valid SetLog.valid Travel.mem modeTag)
  all_goals simp only [Links.target,Links.record,Links.number,sourceF,Links.fixedPart,Links.site,
    Annotation.origin,Annotation.pivot,counter,Annotation.left,Annotation.frame,Ledger.entry,
    Annotation.page,Links.context,Annotation.deps,Links.notes,Links.children,
    TreeScan.push,selectedKey,Env.get,Exit.pos,Exit.branch,Cert.pointer,Cert.details,Inputs.pick,
    Exit.neg,note,noteAt,refAt,Store.frameOf,Links.shape,hd,tl,tagTerm,Travel.pair,Travel.size,
    fst,snd,Formula.subst,Term.subst_one,Term.subst_zero,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,History.numberSubst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 5 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end FifthMode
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
