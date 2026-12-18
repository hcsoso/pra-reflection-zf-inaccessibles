import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastIterate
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

namespace Service
namespace Least
namespace Initial
namespace Iterate
open Reindex

def atState (k : Nat) (A : Aux.F) (N table p b w i t : Term n) :=
  stackInput k A N table p b (fst t) w i i (values t) (trees t)

def changeState (A : Aux.F) (el : Proof Δ (.eq (fst t) log))
    (ex : Proof Δ (.eq (values t) xs)) (ec : Proof Δ (.eq (trees t) cs))
    (h : Proof Δ (stackInput k A N table p b log w i i xs cs)) :
    Proof Δ (atState k A N table p b w i t) := by
  have e := Proof.conjRight h
  have f := Proof.conjRight e
  have g := Proof.conjRight f
  have rows := Proof.conjRight g
  refine .conjIntro (.conjLeft h) (.conjIntro (.conjLeft e) (.conjIntro (.conjLeft f)
    (.conjIntro (.conjLeft g) (.conjIntro ((mapOne Lists.size ex).eqTrans (.conjLeft rows))
      (.conjIntro ((mapOne Lists.size ec).eqTrans (.conjLeft (.conjRight rows))) ?_)))))
  exact (mapTwo _ (.refl _) (mapTwo .pairCode
    (mapTwo .pairCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode el (mapOne Lists.size el))))) (.refl _))
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode ex ec)))).eqTrans (.conjRight (.conjRight rows))

def packedState (A : Aux.F) (eq : Proof Δ (.eq t (pack log xs cs)))
    (h : Proof Δ (stackInput k A N table p b log w i i xs cs)) :
    Proof Δ (atState k A N table p b w i t) :=
  changeState A (Annotation.head eq) (Annotation.head (Annotation.tail eq))
    (Annotation.tail (Annotation.tail eq)) h

def law (k : Nat) (A : Aux.F) (N table p b w a i : Term n) :=
  Formula.imp (atState k A N table p b w .zero a)
    (atState k A N table p b w i (run k A i a N p b w))

def base (k : Nat) (A : Aux.F) (N table p b w a : Term n) :
    Proof Δ (law k A N table p b w a .zero) := by
  let Φ := atState k A N table p b w .zero a
  have eq := zero (Δ := Φ :: Δ) k A a N p b w
  have tail := mapOne .rightCode eq
  exact .impIntro (changeState A (mapOne .leftCode eq) (mapOne .leftCode tail)
    (mapOne .rightCode tail) (.logical (.premise .zero)))

def advance (A : Aux.F) (ih : Proof Δ (law k A N table p b w a i)) :
    Proof Δ (law k A N table p b w a (.unary .succ i)) := by
  let Φ := atState k A N table p b w .zero a
  have old := Proof.impElim (PRA.under Φ ih) (.logical (.premise .zero))
  exact .impIntro (packedState A (step k A i a N p b w) (followStack A old))

theorem substRun {m : Nat} (k : Nat) (A : Aux.F) (i a N p b w : Term n) (σ : Fin n → Term m) :
    (run k A i a N p b w).subst σ =
      run k A (i.subst σ) (a.subst σ) (N.subst σ) (p.subst σ) (b.subst σ) (w.subst σ) := by
  unfold run
  rw [Term.subst]
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (fun i => Fin.elim0 i)))))) j <;> rfl

theorem free (k : Nat) (A : Aux.F) (N table p b w i t : Term n) :
    QuantifierFree (atState k A N table p b w i t) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))

set_option maxHeartbeats 1000000 in
theorem substLaw {m : Nat} (k : Nat) (A : Aux.F) (N table p b w a i : Term n) (σ : Fin n → Term m) :
    (law k A N table p b w a i).subst σ = law k A (N.subst σ) (table.subst σ) (p.subst σ)
      (b.subst σ) (w.subst σ) (a.subst σ) (i.subst σ) := by
  simp only [law,atState,stackInput,Command.pointer,controls,Env.live,Env.peak,Env.obj,Env.nums,
    Env.packed,Ledger.Minimum.savedFrame,DiagonalRead.accepts,Ledger.Minimum.question,Internal.lower,
    required,Ledger.Minimum.goal,Shelf.valid,Parametric.Checked.checks,Inputs.aligned,Inputs.passes,
    Inputs.bad,Inputs.bundle,Context.base,ProofTree.config,Nested.world,snapshot,archive,Prefix.Check.paged,
    Prefix.Check.body,Prefix.Check.entries,parts,width,pagesAfter,boardAfter,Series.Dynamic.pagesAt,
    Series.Dynamic.boardAt,Series.Dynamic.output,Permanent.run,runBatch,Target.pair,Series.Dynamic.batchCode,
    Ledger.Minimum.frame,Env.extended,Ledger.Minimum.contextAt,Ledger.Minimum.receiver,
    Ledger.Minimum.parameters,Ledger.Minimum.rest,Travel.mapped,Grid.indices,Exit.neg,TreeScan.push,
    tagTerm,Term.numeral,val,size,pair,fst,snd,tl,values,trees,Formula.subst,substRun,Term.subst_one,
    Term.subst_binary,Term.subst_unary,Term.subst_zero]

def uniform (k : Nat) (A : Aux.F) (N table p b w a i : Term n) :
    Proof Δ (law k A N table p b w a i) := by
  let Φ := law k A (rise N) (rise table) (rise p) (rise b) (rise w) (rise a) (.var 0)
  have all : Proof Δ (.all Φ) := by
    refine .induction Φ (.imp (free _ _ _ _ _ _ _ _ _) (free _ _ _ _ _ _ _ _ _)) ?_ ?_
    · simp only [Φ,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact base _ _ _ _ _ _ _ _
    · simp only [Φ,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance A (.logical (.premise .zero)))
  simpa only [Φ,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def seed (A : Aux.F) (log w d c : Term n) :=
  pack log (TreeScan.push d .zero) (rootTrees A w d c)

def complete (k : Nat) (A : Aux.F) (N table p b log w d c labels i : Term n) :=
  let t := run k A i (seed A log w d c) N p b w
  Formula.imp (seedInput k A N table p b log w d c)
    (stackOutput k A N table p b (fst t) labels w i i (values t) (trees t))

def build (A : Aux.F) (i labels : Term n)
    (h : Proof Δ (seedInput k A N table p b log w d c)) :
    let t := run k A i (seed A log w d c) N p b w
    Proof Δ (stackOutput k A N table p b (fst t) labels w i i (values t) (trees t)) :=
  atOffset A labels (.impElim (uniform k A N table p b w (seed A log w d c) i)
    (packedState A (.refl _) (seedStack A h)))

def completeInPRA (k : Nat) (A : Aux.F) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (complete k A (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (build A _ _ (.logical (.premise .zero)))

end Iterate
end Initial
end Least
end Service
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
