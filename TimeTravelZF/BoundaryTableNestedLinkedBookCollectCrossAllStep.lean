import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossMinimumRun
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
namespace ServiceLoop
open Left.Register (clock papers localData clauses)
open Answer.Queue (decision supported)
def waitingAt (t : Term n) :=
  Formula.eq (Annotation.left (note (Left.Register.selected t))) .zero

def regularAt (t : Term n) := Left.Register.modeAt 1 t

theorem regularFree (t : Term n) : QuantifierFree (regularAt t) := by
  repeat' first | apply QuantifierFree.imp | apply QuantifierFree.conj | apply QuantifierFree.eq | apply QuantifierFree.falsum

set_option linter.unusedSimpArgs false in
theorem regularSubst {m : Nat} (σ : Fin n → Term m) (t : Term n) :
    (regularAt t).subst σ = regularAt (t.subst σ) := by
  simp only [regularAt,Left.Register.modeAt,Formula.neg,Formula.subst,Service.mode,
    Left.Register.selected,Left.Register.clauses,selectedKey,note,noteAt,Cert.pointer,
    Cert.details,Inputs.pick,Exit.neg,Annotation.left,Annotation.frame,Support.Check.which,
    Env.get,TreeScan.push,History.numberSubst,Exit.pos,Exit.branch,Term.subst_zero,
    Term.subst_one,tl,hd,pair,fst,snd,tagTerm,Term.subst_unary,Term.subst_binary,
    Term.subst_ternary,Term.numeral]
  all_goals rfl


def policyForLoop (k : Nat) (init : Program 1) (rest fallback : Program 3) :=
  Driver.policyFor k init rest (decision k fallback)

def choose (P Q : Program 2) :=
  Program.ifOne (Inputs.Test.code (regularAt (.var 1))) P Q

def updateCall (k : Nat) (init : Program 1) (rest fallback : Program 3) :=
  Program.ifOne (Inputs.Test.code (supported (.var 1))) (Answer.Queue.updateCall k init rest fallback)
    (choose (Refill.machine k (policyForLoop k init rest fallback)) (Lower.program k Ledger.Minimum.Gate.catalog))

def advanced (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table t u : Term n) :=
  Formula.conj (Internal.lower (clock u) (.unary .succ (clock t)))
    (strong k init rest fallback scanner a table u)

def relocate (eq : Proof Δ (.eq t u)) (old : Proof Δ (strong k init rest fallback scanner a table t)) :
    Proof Δ (strong k init rest fallback scanner a table u) :=
  .conjIntro (Left.Dual.move eq (.conjLeft old)) (Vault.move eq (.conjRight old))

def change (eq : Proof Δ (.eq u v)) (old : Proof Δ (advanced k init rest fallback scanner a table t v)) :
    Proof Δ (advanced k init rest fallback scanner a table t u) :=
  .conjIntro (replaceBound (mapOne .leftCode (mapOne .leftCode eq.symmEq)) (.refl _) (.conjLeft old))
    (relocate eq.symmEq (.conjRight old))

def branch (old : Proof Δ (strong k init rest fallback scanner a table t))
    (yes : Proof Δ (waitingAt t))
    (no : Proof Δ (supported t).neg) :
    let R := Refill.machine k (policyForLoop k init rest fallback)
    let M := Lower.program k Ledger.Minimum.Gate.catalog
    Proof Δ (advanced k init rest fallback scanner a table t (.binary (choose R M) a t)) := by
  let R := Refill.machine k (policyForLoop k init rest fallback)
  let M := Lower.program k Ledger.Minimum.Gate.catalog
  let σ := Path.binaryArgs a t
  have chk := Inputs.Test.correct σ (regularFree (.var 1))
  rw [regularSubst] at chk
  refine TreeScan.Orient.split (regularAt t) ?_ ?_
  · have tag : Proof (regularAt t :: Δ) (regularAt t) := .logical (.premise .zero)
    have h := Refill.run (PRA.under _ old) tag
    have eq := TreeScan.Orient.selectYes (u := R) (v := M) (chk.give tag) (.refl _)
    exact change eq (.conjIntro (replaceBound (Proof.conjLeft h).symmEq (.refl _)
      (withinPrev (withinPrev (withinSelf _)))) (.conjRight h))
  · let B := (regularAt t).neg
    have neg : Proof (B :: Δ) B := .logical (.premise .zero)
    have step := Answer.Queue.classify (Proof.conjLeft old) no
    have opts := Proof.impElim (Proof.conjRight (Proof.conjRight step)) yes
    have mode := Proof.impElim (PRA.under B opts) (.impIntro (.impElim (PRA.under _ neg)
      (.conjIntro (PRA.under _ (PRA.under _ yes)) (.conjLeft (.logical (.premise .zero))))))
    have tag : Proof (B :: Δ) (Left.Register.modeAt 2 t) := .conjIntro (PRA.under B yes) (.conjLeft mode)
    have h := Lower.run (PRA.under B old) tag
    have skip : Proof (B :: Δ) (Formula.eq (.app (Inputs.Test.code (regularAt (.var 1))) σ) .one).neg :=
      .impIntro (.impElim (PRA.under _ neg) (chk.take assumeEq))
    have eq := TreeScan.Orient.selectNo (u := R) (v := M) skip (.refl _)
    exact change eq (.conjIntro (replaceBound (Proof.conjLeft h).symmEq (.refl _) (withinSelf _)) (.conjRight h))

def dispatchCall (old : Proof Δ (strong k init rest fallback scanner a table t))
    (yes : Proof Δ (waitingAt t)) :
    Proof Δ (advanced k init rest fallback scanner a table t (.binary (updateCall k init rest fallback) a t)) := by
  let R := Refill.machine k (policyForLoop k init rest fallback)
  let M := Lower.program k Ledger.Minimum.Gate.catalog
  let P := Answer.Queue.updateCall k init rest fallback
  let σ := Path.binaryArgs a t
  have chk := Inputs.Test.correct σ (Answer.Queue.supportedFree (.var 1))
  rw [Answer.Queue.supportedSubst] at chk
  refine TreeScan.Orient.split (supported t) ?_ ?_
  · have tag : Proof (supported t :: Δ) (supported t) := .logical (.premise .zero)
    have h := Answer.Queue.dispatchCall (PRA.under _ (Proof.conjLeft old)) tag
    have saved := Vault.saveCall (PRA.under _ old) tag
    exact change (TreeScan.Orient.selectYes (u := P) (v := choose R M) (chk.give tag) (.refl _))
      (.conjIntro (withinPrev (.conjLeft h)) (.conjIntro (.conjRight h) saved))
  · have neg : Proof ((supported t).neg :: Δ) (supported t).neg := .logical (.premise .zero)
    have skip : Proof ((supported t).neg :: Δ) (Formula.eq (.app (Inputs.Test.code (supported (.var 1))) σ) .one).neg :=
      .impIntro (.impElim (PRA.under _ neg) (chk.take assumeEq))
    exact change (TreeScan.Orient.selectNo (u := P) (v := choose R M) skip (.refl _))
      (branch (PRA.under _ old) (PRA.under _ yes) neg)
end ServiceLoop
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
