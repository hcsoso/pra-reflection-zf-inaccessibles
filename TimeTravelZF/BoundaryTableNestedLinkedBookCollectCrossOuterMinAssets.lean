import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterMinSave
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace LeastLeaf
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)



namespace Journal
open Service.Least (Initial.pivotAt Initial.pagesAfter Initial.nextLog Initial.nextTrees Initial.nextValue)
open Service.Least.Initial.Journal (bookAt tokens proofsAt)
open RowBatch (kept)
open Ledger.Minimum (savedFrame question)
open Travel (snoc)

def assets (k : Nat) (N table p b log shelf labels tape w ctx xs cs : Term n) :=
  Formula.conj (RowBatch.kept k N table p b log labels tape w ctx xs cs)
    (.conj (Credit.funded log) (Scan.holds k labels tape p log shelf))

theorem assetsFree (k : Nat) (N table p b log shelf labels tape w ctx xs cs : Term n) :
    QuantifierFree (assets k N table p b log shelf labels tape w ctx xs cs) :=
  .conj (RowBatch.keptFree _ _ _ _ _ _ _ _ _ _ _ _) (.conj (.eq _ _) (.eq _ _))

theorem substAssets {m : Nat} (σ : Fin n → Term m) (k : Nat) (N table p b log shelf labels tape w ctx xs cs : Term n) :
    (assets k N table p b log shelf labels tape w ctx xs cs).subst σ =
      assets k (N.subst σ) (table.subst σ) (p.subst σ) (b.subst σ) (log.subst σ) (shelf.subst σ) (labels.subst σ) (tape.subst σ) (w.subst σ) (ctx.subst σ) (xs.subst σ) (cs.subst σ) := by
  simp only [assets,RowBatch.substKept,Credit.funded,Entries.allAt,Scan.holds,Inputs.passes,
    Store.params,Inputs.bad,ProofTree.config,size,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def schema (k : Nat) : Formula 12 := assets k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
def values (N table p b log shelf labels tape w ctx xs cs : Term n) : Fin 12 → Term n :=
  (Fin.cases N (Fin.cases table (Fin.cases p (Fin.cases b (Fin.cases log (Fin.cases shelf (Fin.cases labels (Fin.cases tape (Fin.cases w (Fin.cases ctx (Fin.cases xs (Fin.cases cs Fin.elim0))))))))))))

theorem inst (k : Nat) (N table p b log shelf labels tape w ctx xs cs : Term n) :
    (schema k).subst (values N table p b log shelf labels tape w ctx xs cs) = assets k N table p b log shelf labels tape w ctx xs cs := by
  unfold schema
  rw [substAssets]
  rfl

def reindex (ep : Proof Δ (.eq P p)) (eb : Proof Δ (.eq B b))
    (ed : Proof Δ (.eq D log)) (es : Proof Δ (.eq S shelf))
    (el : Proof Δ (.eq L labels)) (eh : Proof Δ (.eq H tape))
    (old : Proof Δ (assets k N table p b log shelf labels tape w ctx xs cs)) :
    Proof Δ (assets k N table P B D S L H w ctx xs cs) := by
  rw [← inst] at old ⊢
  refine Annotation.transport (A := schema k) (σ := values N table p b log shelf labels tape w ctx xs cs)
    (assetsFree _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ old
  exact consEq (.refl _) (consEq (.refl _) (consEq ep.symmEq (consEq eb.symmEq
    (consEq ed.symmEq (consEq es.symmEq (consEq el.symmEq (consEq eh.symmEq
      (fun _ => .refl _))))))))

def birth (flag : Term n)
    (store : Proof Δ (Store.holds k N table p log shelf))
    (book : Proof Δ (Book.holds k labels p log shelf))
    (old : Proof Δ (assets k N table p b log shelf labels tape w ctx xs cs)) :
    Proof Δ (assets k N table (savedPage p b) (Series.Dynamic.put k N p b flag)
      log shelf (snoc labels .zero) (snoc tape .zero) w ctx xs cs) := by
  have tracked := Proof.conjLeft (Proof.conjLeft old)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight tracked))
  have arch := Proof.conjRight (Proof.conjLeft tracked)
  refine .conjIntro (RowBatch.grow .zero flag .zero .one
    (.binary (Machine.upperEdges k) b .zero) (.conjLeft old))
    (.conjIntro (.conjLeft (.conjRight old)) ?_)
  exact Vault.grow (fun h => Travel.Birth.old (Source.cell b .zero) h)
    (Ticket.extendOne _ _) len arch store book (Ticket.extendOne _ _) (Vault.longer _ _)
    (.conjRight (.conjRight old))

end Journal
end LeastLeaf
end Numeric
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
