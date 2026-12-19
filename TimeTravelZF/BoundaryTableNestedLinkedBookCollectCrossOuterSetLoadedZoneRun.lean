import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedZone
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
namespace Zone
open Region.Archive (replaceControls rewriteState addRoof)
set_option pp.maxSteps 200
set_option maxHeartbeats 720000

def atBoard (k : Nat) (src : Row n) := Region.Archive.state k src.log src.board

def matched (eq : Proof Δ (matchesRow dst src)) (old : Proof Δ (atBoard k src)) :
    Proof Δ (atBoard k dst) :=
  rewriteState (.conjLeft eq) (.conjLeft (.conjRight eq)) old

def standard (old : Proof Δ (atBoard k src)) (ok : Proof Δ (History.transition k cfg src dst t)) :
    Proof Δ (atBoard k dst) :=
  Region.Archive.next old ok

def numeral (ok : Proof Δ (Batch.allowed k src x))
    (out : Proof Δ (.eq R (encode (Batch.write k cfg src x i)))) (old : Proof Δ (atBoard k src)) :
    Proof Δ (atBoard k (decode R)) :=
  matched (src := Batch.write k cfg src x i) (decodeEq out)
    (.impElim (rowAll _ _ _ _ _ _) (.conjIntro (Batch.chargedLive (.conjRight ok)) (debitState old)))

def batchStep (out : Proof Δ (.eq R (Batch.update k a v z)))
    (ok : Proof Δ (Batch.guard k a v z)) (old : Proof Δ (atBoard k (decode v))) :
    Proof Δ (atBoard k (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Generate.updateEq _ _ _ _)))
    exact standard (PRA.under A old) (generatedStep eq (.impElim (.conjLeft (PRA.under A ok)) choice))
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    have eq := (PRA.under B out).eqTrans ((mapThree .ifZero
      (.impElim (zeroCases _) choice) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
    exact numeral (.impElim (.conjRight (PRA.under B ok)) choice) eq (PRA.under B old)

def advanceWord (out : Proof Δ (.eq R (Batch.Mixed.update k a v z)))
    (ok : Proof Δ (Batch.Mixed.guard k a v z)) (old : Proof Δ (atBoard k (decode v))) :
    Proof Δ (atBoard k (decode R)) := by
  let A := Formula.eq (fst z) .zero
  let B := nonzeroTerm (fst z)
  refine Orient.split A ?_ ?_
  · have choice : Proof (A :: Δ) A := assumeEq
    have eq := (PRA.under A out).eqTrans ((mapThree .ifZero choice (.refl _) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (Batch.machineEq _ _ _ _)))
    exact batchStep eq (.impElim (.conjLeft (PRA.under A ok)) choice) (PRA.under A old)
  · have choice : Proof (B :: Δ) B := .logical (.premise .zero)
    exact Batch.Mixed.splitPaid (PRA.under B out) (PRA.under B ok) choice
      (fun hx eq => matched (src := History.Insertion.issue k (Generate.config a) (decode v) (snd z))
        (decodeEq eq) (issued _ hx (PRA.under _ (PRA.under B old))))
      (fun _ eq => matched (src := Batch.Roofs.write k (Generate.config a) (decode v) (.unary .succ (snd z)))
        (decodeEq eq) (.impElim (roofAll _ _ _ _ _) (debitState (PRA.under _ (PRA.under B old)))))

def atTime (k : Nat) (policy : Program 3) (g i : Term n) :=
  atBoard k (Batch.Mixed.now k policy g i)



def beginAt (k : Nat) (policy : Program 3) (a : Term n) :
    let src := Batch.Mixed.now k policy (SourceBudget.input k a) .zero
    Proof Δ (Region.Archive.state k src.log src.board) := by
  have e := (Batch.Mixed.startEq (Δ := Δ) k policy (SourceBudget.input k a)).eqTrans (Generate.seedEq _ _ _)
  exact rewriteState (leftField (leftField (leftField e))) (rightField (leftField (leftField e)))
    (Region.Archive.roofs _ _ (Region.Archive.rootState k _ a) 4)


def claim (k : Nat) (policy : Program 3) (g i : Term n) :=
  Formula.imp (atTime k policy g .zero)
    (.imp (Inputs.passes (Batch.Mixed.check k policy) i g) (atTime k policy g i))

def progress (ih : Proof Δ (claim k policy g i)) :
    Proof Δ (claim k policy g (.unary .succ i)) := by
  let A := atTime k policy g .zero
  let B := Inputs.passes (Batch.Mixed.check k policy) (.unary .succ i) g
  have tests : Proof (B :: A :: Δ) B := assumeEq
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih))
    (.logical (.premise (.succ .zero)))) (Inputs.previous tests)
  exact .impIntro (.impIntro (advanceWord (Batch.Mixed.succEq _ _ _ _)
    (Batch.Mixed.read (Inputs.lastTest tests)) old))

theorem claimSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3) (g i : Term n) :
    (claim k policy g i).subst σ = claim k policy (g.subst σ) (i.subst σ) := by
  simp only [claim,atTime,atBoard,substState,Generate.decode,Batch.Mixed.now,Batch.Mixed.reg,
    fst,snd,Inputs.passes,Inputs.bad,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def inductionProof (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (claim k policy g i) := by
  let A := claim k policy (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (qf _ _ _) (.imp (.eq _ _) (qf _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (progress (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all


def reached (steps : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i (SourceBudget.input k a))) :
    Proof Δ (atTime k policy (SourceBudget.input k a) i) :=
  .impElim (.impElim (inductionProof _ _ _ _) (beginAt _ _ _)) steps



def ordered (steps : Proof Δ (Inputs.passes (Batch.Mixed.check k policy) i (SourceBudget.input k a))) :
    Proof Δ (Region.board k (Batch.Mixed.now k policy (SourceBudget.input k a) i).board) :=
  .conjLeft (.conjLeft (.conjRight (reached steps)))

def orderedInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.imp (Inputs.passes (Batch.Mixed.check k policy) (.var 0) (SourceBudget.input k (.var 1)))
      (Region.board k (Batch.Mixed.now k policy (SourceBudget.input k (.var 1)) (.var 0)).board)))) :=
  .allIntro (.allIntro (.impIntro (ordered (.logical (.premise .zero)))))

end Zone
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
