import TimeTravelZF.CertificateSessionCollectionFilePair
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
namespace CollectionFile
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open TreeScan.ClosedUse (form)

def filed (k : Nat) (N table p labels tape log shelf : Term n) :=
  Formula.conj (Service.Least.Drawing.stored k N table p labels log shelf)
    (.conj (Vault.Scan.holds k labels tape p log shelf) (Credit.funded log))

def add {j₀ : Nat} (big : 5 < j₀+1) (x z y f : Term n)
    (slot : Proof Δ (Travel.slot p d u))
    (clock : Proof Δ (.eq d (.unary .succ A)))
    (old : Proof Δ (filed k N table p labels tape log shelf)) :
    Proof Δ (filed k N table p labels tape (logged (j₀+1) k N x z u A d log y f)
      (snoc shelf .zero)) := by
  let t := stamp (j₀+1) k N x z u A d y
  let r := reference log f .zero .zero .zero
  have noteEq := Proof.refl (Δ := Δ) t
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail noteEq)))))
  have stamp := (mapOne .leftCode (mapOne .rightCode (Annotation.head pivot))).eqTrans
    (Birth.timeEq _ _ _)
  have pos := (Fresh.indexAt (Δ := Δ) t r).eqTrans ((mapOne .succ stamp).eqTrans clock.symmEq)
  have hit := (mapTwo Lists.lookup (.refl p) pos).eqTrans slot
  have fields := Annotation.tail (Annotation.tail (Annotation.tail pivot))
  have ref := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) r)))
  have prior := Proof.conjLeft old
  have store := Proof.conjLeft prior
  have both := Proof.conjRight prior
  have more := Proof.conjRight old
  have tail := more
  have view := Store.fieldsAt (Proof.refl (Δ := Δ) (Links.target t r))
  have scope := (Proof.conjLeft (Proof.conjRight view)).eqTrans ref
  have inputs := (Proof.conjRight (Proof.conjRight view)).eqTrans (Annotation.tail fields)
  have empty : Proof Δ (Vault.checked k labels tape (snapshot k p (Env.get p (Saved.index (Links.target t r))))
      (Store.frameOf (Links.target t r)) .zero .zero .zero) :=
    .conjIntro (Inputs.initial _ _) (.conjIntro (Left.ReserveCheck.empty _ _) (Check.empty _ _ _))
  refine .conjIntro (.conjIntro (Store.appendTarget store (Grid.inside hit)
    (Store.retag (Annotation.head fields) ref (Annotation.tail fields) (.refl _)
      (Shelf.empty _ _ _ _ _ _ _ _))) (.conjIntro ?_ ?_))
    (.conjIntro (Vault.Scan.append (.conjLeft store) (.conjLeft tail)
      (Vault.Scan.retag (.refl _) (.refl _) scope inputs (.refl _) empty))
      (Credit.add (t := t) (.conjRight tail) ?_ r))
  · exact Book.append (.conjLeft store) (.conjLeft both) (Book.retag scope inputs (.refl _)
      (.conjIntro (Ledger.Physical.empty _) (TreeCheck.empty _ _)))
  · exact ArithmeticReturn.append (t := t) (r := r) (.conjRight both) (Annotation.head (Proof.refl r))
      (ArithmeticReturn.cast ref (Annotation.tail fields) Deep.empty)
  · have tag := (mapOne .leftCode (mapOne .pred (mapOne .leftCode (Annotation.head fields)))).eqTrans
      ((mapOne .leftCode (mapOne .pred (pairFields.left _ _))).eqTrans (headEq _ _))
    exact .impIntro (.impIntro (.absurd (.impElim (Anchor.distinct (j₀+1) 4 (by omega))
      ((PRA.under _ (PRA.under _ tag.symmEq)).eqTrans assumeEq))))


def record (k : Nat) (N table p labels tape log shelf : Term n) :=
  Formula.conj (filed k N table p labels tape log shelf)
    (PageTest.holds (Collect.program k) N p log)

def law (k : Nat) (σ : Fin 13 → Term n) :=
  let N := σ 0
  let table := σ 1
  let p := σ 2
  let labels := σ 3
  let tape := σ 4
  let log := σ 5
  let shelf := σ 6
  let x := σ 7
  let z := σ 8
  let u := σ 9
  let a := σ 10
  let d := σ 11
  let y := σ 12
  let after := Collect.Callback.graph.logAt k N x z u a d log y
  Formula.imp (record k N table p labels tape log shelf)
    (.imp (Travel.slot p d u) (.imp (.eq d (.unary .succ a))
    (.imp (.eq (width k u) (.unary .succ x))
    (.imp (Env.live x (Env.obj y)) (.imp (Collect.domain k u y)
      (record k N table p labels tape after (snoc shelf .zero)))))))

def write (old : Proof Δ (record k N table p labels tape log shelf))
    (slot : Proof Δ (Travel.slot p d u))
    (time : Proof Δ (.eq d (.unary .succ a)))
    (widthEq : Proof Δ (.eq (width k u) (.unary .succ x)))
    (live : Proof Δ (Env.live x (Env.obj y)))
    (dom : Proof Δ (Collect.domain k u y)) (z : Term n) :
    Proof Δ (record k N table p labels tape
      (Collect.Callback.graph.logAt k N x z u a d log y) (snoc shelf .zero)) :=
  .conjIntro (add Collect.Callback.graph.large x z y (form Collect.Callback.graph.source)
    slot time (.conjLeft old))
    (Collect.Callback.graph.register (replaceBound widthEq.symmEq (.refl _) (withinNext live))
      slot time dom (.conjRight old) x z)

def proof (k : Nat) (σ : Fin 13 → Term n) : Proof [] (law k σ) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  exact write (k := k) (N := σ 0) (table := σ 1) (p := σ 2) (labels := σ 3)
    (tape := σ 4) (log := σ 5) (shelf := σ 6) (x := σ 7) (u := σ 9) (a := σ 10)
    (d := σ 11) (y := σ 12)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)) (σ 8)

theorem lawSub (k : Nat) (σ : Fin 13 → Term n) : (law k Term.var).subst σ = law k σ := by
  (subst_formulas law)
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 13 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end CollectionFile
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