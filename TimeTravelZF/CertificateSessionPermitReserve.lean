import TimeTravelZF.CertificateSessionDirectRows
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


namespace PermitReserve
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 6000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth renaming transport → transportPages
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)

def bundle (k : Nat) (g v labels tape table log : Term n) :=
  let src := Generate.decode v
  let N := (header g).budget
  Formula.conj (PairFilter.retained k N src.log src.board labels log)
    (fundedPages k labels tape N src.log table log)

def single (state : Proof Δ (secure k g v))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (pages : Proof Δ (.eq (Generate.decode s).log
      (savedPage (Generate.decode v).log (debit (Generate.decode v).board))))
    (old : Proof Δ (bundle k g v labels tape table log)) :
    Proof Δ (bundle k g s (padLabels labels 1) (padLabels tape 1) table log) := by
  let src := Generate.decode v
  let b := debit src.board
  have archive := Proof.conjRight (Proof.conjRight state)
  have ext : Proof Δ (PairFilter.retained k (header g).budget src.log src.board (padLabels labels 1) log) :=
    SetLog.advance (fun h => h) (fun hit => padKeep 1 hit) (.conjLeft old)
  have filter := PairFilter.addPage b (PairFilter.changeLog b (.refl src.log) ext)
  exact .conjIntro (PairFilter.changeLog _ pages filter)
    (SetBirth.move pages (SetBirth.blank b .zero pos archive (.conjRight old)))

def doubleStep (state : Proof Δ (secure k g v))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (pages : Proof Δ (.eq (Generate.decode s).log (Insertion.roofs k (header g) (Generate.decode v)).log))
    (old : Proof Δ (bundle k g v labels tape table log)) :
    Proof Δ (bundle k g s (padLabels labels 2) (padLabels tape 2) table log) := by
  exact .conjIntro (PairFilter.carry (g := g) (v := v) (s := s) pages (.conjLeft old))
    (PairFunding.carry (g := g) (v := v) (s := s) pages (.conjRight state) pos (.conjRight old))

def law (k count : Nat) (σ : Fin 7 → Term n) :=
  let g := σ 0
  let v := σ 1
  let src := Generate.decode v
  let dst := Generate.decode (σ 2)
  let N := (header g).budget
  let b := debit src.board
  let items := fun r l t => bundle k g r l t (σ 5) (σ 6)
  Formula.imp (secure k g v) (.imp (Inputs.inRange src.log .zero)
    (.imp (.eq dst.log (Series.logAt k N src.log b .zero count))
    (.imp (items v (σ 3) (σ 4))
      (items (σ 2) (padLabels (σ 3) count) (padLabels (σ 4) count)))))

def oneProof (k : Nat) : Proof [] (law k 1 Term.var) :=
  .impIntro (.impIntro (.impIntro (.impIntro (single
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

def twoProof (k : Nat) : Proof [] (law k 2 Term.var) :=
  .impIntro (.impIntro (.impIntro (.impIntro (doubleStep
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

open CutFiles (padSub)
set_option linter.unusedSimpArgs false in
theorem lawSub (count : Nat) (σ : Fin 7 → Term n) : (law k count Term.var).subst σ = law k count σ := by
  simp only [law,bundle,Formula.subst,secureSub,History.seriesSubst,padSub,Term.subst]
  (subst_formulas PairFilter.retained SetLog.valid fundedPages Inputs.inRange)
  all_goals simp only [padSub,Generate.decode,History.header,fst,snd,chargedBody,debit,Target.body,
    Target.pair,parts,Command.charge,Command.pointer,companions,controls,Travel.pair,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2} {count : Nat}
    (rule : Proof [] (law k count Term.var))
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k count Term.var) < S.arity)
    (σ : Fin 7 → Term n) : Procedure S Δ (law k count σ) := by
  rw [← lawSub]
  exact .fixed σ rule bound

end PermitReserve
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
