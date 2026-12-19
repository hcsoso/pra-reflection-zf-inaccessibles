import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchBank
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
namespace MixedRow
open Vault.RowBatch
open Path.Retain Ledger.Seal
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
def retained (k : Nat) (N table p b labels log shelf : Term n) :=
  Formula.conj (.eq (size labels) (size p))
    (.conj (security k N p b labels log)
      (.conj (Store.holds k N table p log shelf) (Book.holds k labels p log shelf)))

def move (pages : Proof Δ (.eq P p)) (tape : Proof Δ (.eq L labels)) (B : Term n)
    (old : Proof Δ (retained k N table p b labels log shelf)) :
    Proof Δ (retained k N table P B L log shelf) := by
  have rest := Proof.conjRight old
  have safe := Permit.rebase B pages (Proof.conjLeft rest)
  have both := Proof.conjRight rest
  have len := (mapOne Lists.size tape).eqTrans ((Proof.conjLeft old).eqTrans (mapOne Lists.size pages).symmEq)
  have book := mapTwo .pairCode (mapTwo .pairCode tape (mapTwo .pairCode (Proof.refl .zero)
    (mapTwo .pairCode pages (Proof.refl log)))) (Proof.refl shelf)
  refine .conjIntro len (.conjIntro (.conjIntro (.conjLeft safe)
    (.conjIntro (.conjLeft (.conjRight safe)) ?_)) (.conjIntro (Store.relocate pages (.conjLeft both))
      ((mapTwo (Inputs.check (Book.test k)) (.refl _) book).eqTrans (.conjRight both))))
  exact (mapTwo (Inputs.check (Entries.step (SetLog.filter Support.Check.Origin.inspect))) (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) tape))).eqTrans
      (.conjRight (.conjRight safe))

theorem free (k : Nat) (N table p b labels log shelf : Term n) :
    QuantifierFree (retained k N table p b labels log shelf) :=
  .conj (.eq _ _) (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
    (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)))


def pushLabel (B l : Term n) (id : Proof Δ (Identity.archive k p))
    (old : Proof Δ (retained k N table p b labels log shelf)) :
    Proof Δ (retained k N table (savedPage p b) B (Travel.snoc labels l) log shelf) := by
  have len := Proof.conjLeft old
  have safe := Permit.appendPage B (Proof.conjLeft (Proof.conjRight old))
  have both := Proof.conjRight (Proof.conjRight old)
  have prior := SetLog.advance (t := snapshot k (savedPage p b) B) (fun h => h)
    (fun h => Travel.Birth.keep l h) (Proof.conjRight safe)
  have sz := (Travel.Birth.length labels l).eqTrans
    ((mapOne .succ len).eqTrans (Target.appendSize p b).symmEq)
  refine .conjIntro sz (.conjIntro (.conjIntro (.conjLeft safe) prior)
    (.conjIntro (Store.growArchive b (.conjLeft both))
      (Book.grow (fun h => Travel.Birth.old (Source.cell b .zero) h) ?_ len id
        (.conjLeft both) (.conjRight both))))
  simp only [rise,Travel.snoc,TreeScan.push,Term.rename_binary,Term.rename_zero]
  exact fun h => Travel.Birth.keep (rise l) h


def result (k : Nat) (N table p b labels log shelf x i : Term n) :=
  retained k N table (Numerals.pagesAt k N p b x i) (boardAt k N p b x i)
    (Prefix.tags labels i) log shelf

def law (k : Nat) (N table p b labels log shelf x i : Term n) :=
  Formula.imp (inBoard k b x) (.imp (Identity.state k p b)
    (.imp (retained k N table p b labels log shelf)
      (result k N table p b labels log shelf x i)))

def start (k : Nat) (N table p b labels log shelf x : Term n) :
    Proof Δ (law k N table p b labels log shelf x .zero) := by
  let A := inBoard k b x
  let B := Identity.state k p b
  let C := retained k N table p b labels log shelf
  have hx : Proof (C :: B :: A :: Δ) A := .logical (.premise (.succ (.succ .zero)))
  have id : Proof (C :: B :: A :: Δ) B := .logical (.premise (.succ .zero))
  have old : Proof (C :: B :: A :: Δ) C := .logical (.premise .zero)
  have eq := readBack (firstOutput N p hx)
  exact .impIntro (.impIntro (.impIntro (move (leftField eq)
    ((Prefix.first _).eqTrans (extendEq _ _).symmEq) _
      (pushLabel b (Numerals.label .zero) (.conjRight id) old))))

def advance (ih : Proof Δ (law k N table p b labels log shelf x i)) :
    Proof Δ (law k N table p b labels log shelf x (.unary .succ i)) := by
  let A := inBoard k b x
  let B := Identity.state k p b
  let C := retained k N table p b labels log shelf
  have hx : Proof (C :: B :: A :: Δ) A := .logical (.premise (.succ (.succ .zero)))
  have id : Proof (C :: B :: A :: Δ) B := .logical (.premise (.succ .zero))
  have old := Proof.impElim (.impElim (.impElim (PRA.under C (PRA.under B (PRA.under A ih))) hx)
    id) (.logical (.premise .zero))
  have now := Prefix.Check.afterDraw N i hx id
  have eq := readBack (nextOutput (success N p i hx))
  exact .impIntro (.impIntro (.impIntro (move (leftField eq)
    ((Prefix.append _ (.unary .succ i)).eqTrans (extendEq _ _).symmEq) _
      (pushLabel b (Numerals.label (.unary .succ i)) (.conjRight now) old))))

theorem substLaw {m : Nat} (σ : Fin n → Term m) (k : Nat) (N table p b labels log shelf x i : Term n) :
    (law k N table p b labels log shelf x i).subst σ =
      law k (N.subst σ) (table.subst σ) (p.subst σ) (b.subst σ) (labels.subst σ)
        (log.subst σ) (shelf.subst σ) (x.subst σ) (i.subst σ) := by
  simp only [law,result,retained,Prefix.Check.stateSubst,security,Permit.valid,Transfer.Dest.sites,SetLog.valid,
    Store.holds,Book.holds,Store.params,ProofTree.config,Entries.allAt,Inputs.passes,Inputs.bad,
    snapshot,Prefix.Check.paged,Prefix.tags,Prefix.table,Numerals.pagesAt,Numerals.boardAt,
    Numerals.output,Permanent.run,runBatch,Numerals.batchCode,Target.pair,Supply.archive,
    Prefix.Check.body,Prefix.Check.entries,parts,controls,width,Grid.indices,Travel.mapped,
    size,fst,snd,tl,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_ternary,inBoard,Internal.lower]

def uniform (k : Nat) (N table p b labels log shelf x i : Term n) :
    Proof Δ (law k N table p b labels log shelf x i) := by
  let Φ := law k (rise N) (rise table) (rise p) (rise b) (rise labels) (rise log) (rise shelf) (rise x) (.var 0)
  have all : Proof Δ (.all Φ) := by
    refine .induction Φ (.imp (.eq _ _) (.imp (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))
      (.imp (free _ _ _ _ _ _ _ _) (free _ _ _ _ _ _ _ _)))) ?_ ?_
    · simp only [Φ,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact start _ _ _ _ _ _ _ _ _
    · simp only [Φ,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (.logical (.premise .zero)))
  simpa only [Φ,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all


def runRows (j : Term n) (hx : Proof Δ (inBoard k b x)) (id : Proof Δ (Identity.state k p b))
    (old : Proof Δ (retained k N table p b labels log shelf)) :
    Proof Δ (result k N table p (debit b) labels log shelf x j) :=
  .impElim (.impElim (.impElim (uniform _ _ _ _ _ _ _ _ _ _) (Batch.chargedLive hx))
    (Prefix.Check.debitState id)) (move (.refl _) (.refl _) _ old)


end MixedRow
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
