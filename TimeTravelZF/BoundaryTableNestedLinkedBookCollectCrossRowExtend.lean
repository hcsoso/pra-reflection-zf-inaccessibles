import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRowRetain
import TimeTravelZF.BoundaryTableNestedBankOnly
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
namespace RowBatch
open Unary (tracking)
open Path.Retain
open Service.Least.Drawing (moveTrack trackFree)
open Ledger.Seal


def saved (k : Nat) (N p b x j u i : Term n) :=
  Formula.imp (inBoard k b x) (.imp (Travel.slot p j u) (Travel.slot (pagesAt k N p b x i) j u))

theorem savedSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (N p b x j u i : Term n) :
    (saved k N p b x j u i).subst σ =
      saved k (N.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (j.subst σ) (u.subst σ) (i.subst σ) := by
  simp only [saved,inBoard,Travel.slot,Internal.lower,Numerals.pagesAt,Numerals.output,Permanent.run,
    runBatch,Target.pair,Numerals.batchCode,width,pair,tl,fst,Formula.subst,Term.subst_binary,
    Term.subst_ternary,Term.subst_unary]

def saveStep (ih : Proof Δ (saved k N p b x j u i)) :
    Proof Δ (saved k N p b x j u (.unary .succ i)) := by
  let A := inBoard k b x
  let B := Travel.slot p j u
  have hx : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) hx) (.logical (.premise .zero))
  have eq := leftField (readBack (nextOutput (success N p i hx)))
  exact .impIntro (.impIntro (BankTrace.replaceSlot eq (Travel.Birth.old _ old)))

def saveSlot (N i : Term n) (hx : Proof Δ (inBoard k b x)) (hit : Proof Δ (Travel.slot p j u)) :
    Proof Δ (Travel.slot (pagesAt k N p b x i) j u) := by
  let A := saved k (rise N) (rise p) (rise b) (rise x) (rise j) (rise u) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,savedSubst,dropRise,Term.subst,Fin.cases_zero]
      have h : Proof (Travel.slot p j u :: inBoard k b x :: Δ) (inBoard k b x) :=
        .logical (.premise (.succ .zero))
      have eq := leftField (readBack (firstOutput N p h))
      exact .impIntro (.impIntro (BankTrace.replaceSlot eq (Travel.Birth.old _ (.logical (.premise .zero)))))
    · simp only [A,atSuccessor,savedSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (saveStep (.logical (.premise .zero)))
  have out := Proof.allElim i all
  simp only [A,Formula.instantiate,savedSubst,dropRise,Term.subst,Fin.cases_zero] at out
  exact .impElim (.impElim out hx) hit

def extendLabels (labels i : Term n) : Ledger.Extends (rise labels) (rise (Prefix.tags labels i)) := by
  simp only [rise,Prefix.tags,Prefix.table,Term.rename_binary,Term.rename_unary]
  exact fun hit => BankTrace.rows _ hit

def extendTape (tape i : Term n) : Ledger.Extends (rise tape) (rise (blanks tape i)) := by
  simp only [rise,blanks,Labels.blanks,Term.rename_binary,Term.rename_unary]
  exact fun hit => BankTrace.padding _ hit

def lengthBound (tape i : Term n) :
    Proof Δ (Internal.lower (size (Labels.blanks tape i)) (size tape)) := by
  let A := Internal.lower (size (Labels.blanks (rise tape) (.var 0))) (size (rise tape))
  have all : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Formula.instantiate,Internal.lower,size,Labels.blanks,Formula.subst,
        Term.subst_unary,Term.subst_binary,Term.subst,dropRise,Fin.cases_zero]
      exact replaceBound (mapOne Lists.size (Labels.noBlanks _)).symmEq (.refl _) (withinSelf _)
    · simp only [A,atSuccessor,Internal.lower,size,Labels.blanks,Formula.subst,
        Term.subst_unary,Term.subst_binary,Term.subst,stepRise,Fin.cases_zero]
      exact .impIntro (replaceBound (mapOne Lists.size (Labels.addBlank _ _)).symmEq (.refl _)
        (extendBound (Vault.longer _ _) (.logical (.premise .zero))))
  simpa only [A,Formula.instantiate,Internal.lower,size,Labels.blanks,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst,dropRise,Fin.cases_zero] using Proof.allElim i all

def extendScan (hx : Proof Δ (inBoard k b x))
    (pages : Proof Δ (.eq P (pagesAt k N p (debit b) x j)))
    (len : Proof Δ (.eq (size labels) (size p))) (arch : Proof Δ (Identity.archive k p))
    (store : Proof Δ (Store.holds k N table p log shelf))
    (book : Proof Δ (Book.holds k labels p log shelf))
    (old : Proof Δ (Scan.holds k labels tape p log shelf)) :
    Proof Δ (Scan.holds k (Prefix.tags labels j) (blanks tape j) P log shelf) := by
  refine Vault.grow ?_ (extendLabels _ _) len arch store book (extendTape _ _) (lengthBound _ _) old
  intro A l z hit
  exact BankTrace.replaceSlot (PRA.under A pages) (saveSlot N j (PRA.under A (Batch.chargedLive hx)) hit)

end RowBatch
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
