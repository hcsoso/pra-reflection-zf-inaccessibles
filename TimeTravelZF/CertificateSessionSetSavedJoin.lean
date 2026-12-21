import TimeTravelZF.CertificateSessionSetSavedAppend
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


namespace SetSaved
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt


def row (k : Nat) (N table p b log shelf w z v c : Term n) :=
  Shelf.valid k N table p b log (Travel.size log) w
    (TreeScan.push (Shelf.source z) (savedCtx z)) (TreeScan.push v (savedXs z))
    (TreeScan.push c (savedTrees shelf z))

def checked (log shelf z v c : Term n) :=
  ArithmeticReturn.checks log shelf
    (TreeScan.push (Shelf.source z) (savedCtx z)) (TreeScan.push v (savedXs z))
    (TreeScan.push c (savedTrees shelf z))

def restoreLaw (k : Nat) (σ : Fin 11 → Term n) :=
  let N := σ 0
  let table := σ 1
  let p := σ 2
  let b := σ 3
  let log := σ 4
  let shelf := σ 5
  let w := σ 6
  let z := σ 7
  let v := σ 8
  let c := σ 9
  let x := σ 10
  Formula.imp (row k N table p b log shelf w z v c)
    (.conj (.imp (holds log shelf z (targetAt x)) (checked log shelf z v c))
      (.imp (holds log shelf z (Collection.target x)) (checked log shelf z v c)))

def restoreProof (k : Nat) (σ : Fin 11 → Term n) : Proof [] (restoreLaw k σ) :=
  .impIntro (.conjIntro
    (.impIntro (ArithmeticReturn.joinSaved (z := σ 7)
      (.logical (.premise (.succ .zero))) (ArithmeticReturn.insertClear (σ 10))
      (.conjLeft (.conjRight (.logical (.premise .zero))))
      (.conjLeft (.logical (.premise .zero))) (.conjRight (.conjRight (.logical (.premise .zero))))))
    (.impIntro (ArithmeticReturn.joinSaved (z := σ 7)
      (.logical (.premise (.succ .zero))) (ArithmeticReturn.collectClear (σ 10))
      (.conjLeft (.conjRight (.logical (.premise .zero))))
      (.conjLeft (.logical (.premise .zero))) (.conjRight (.conjRight (.logical (.premise .zero)))))))

set_option linter.unusedSimpArgs false in
theorem restoreLawSub (σ : Fin 11 → Term n) : (restoreLaw k Term.var).subst σ = restoreLaw k σ := by
  simp only [restoreLaw,row,checked,holds,Formula.subst,Term.subst]
  (subst_formulas Shelf.valid ArithmeticReturn.checks Deep.aligned Deep.Saved.valid Links.compatible Links.pointsTo Travel.slot Internal.lower)
  all_goals simp only [targetAt,Collection.target,Collection.matrixAt,firstArg,secondArg,bodyArg,TreeScan.instr,TreeScan.fields,TreeScan.argument,savedCtx,savedXs,savedTrees,address,Shelf.source,Links.sourceF,Links.number,Links.target,Links.record,Links.site,Links.fixedPart,
    Links.shape,Denials.rank,Annotation.origin,Annotation.pivot,counter,Annotation.left,Annotation.frame,
    Annotation.page,Links.context,Annotation.deps,Links.notes,Links.children,
    TreeScan.push,selectedKey,Env.get,Exit.pos,Exit.branch,Cert.pointer,Cert.details,Inputs.pick,Exit.neg,
    note,noteAt,refAt,hd,tl,tagTerm,Travel.pair,Travel.size,fst,snd,Formula.subst,Term.subst_one,
    Term.subst_zero,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,History.numberSubst]
  all_goals rfl

def restoreAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (restoreLaw k Term.var) < S.arity)
    (σ : Fin 11 → Term n) : Procedure S Δ (restoreLaw k σ) := by
  rw [← restoreLawSub]
  exact .fixed σ (restoreProof _ _) bound

end SetSaved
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