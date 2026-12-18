import TimeTravelZF.BoundaryTableNestedLoop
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
variable {dst : Term n}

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

namespace Seed
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (Queue.initial)

def grade (k : Nat) (driver : Program 3) (p : Term n) :
    Proof Δ (reserve k driver p .zero) := by
  let g := SourceBudget.input k p
  have eq := (zeroEq (Δ := Δ) k (compile k driver) g).eqTrans (seedEq _ _ _)
  have gradeEq : Proof Δ (.eq (here k driver g .zero).grade (header g).budget) :=
    leftField (rightField (rightField (rightField eq)))
  exact replaceBound gradeEq.symmEq (.refl _) (spare k p (fitOfGap (zeroAdd _)))

def env (k : Nat) (driver : Program 3) (p : Term n) :
    Proof Δ (Env.live (width k (here k driver (SourceBudget.input k p) .zero).board)
      (Env.obj Reindex.emptyFrame)) := by
  have ready := Proof.conjLeft (Launch.begin (Δ := Δ) k (compile k driver)
    (.unary (SourceBudget.fuel k) p) p)
  have live := (Reserve.unpack (Proof.conjRight ready)).hj
  exact Env.liveMap Ledger.emptyObjects (Env.emptyLive
    (extendBound live (incBound (fitOfGap (zeroAdd _)))))

def rootBranch (k : Nat) (p ctx xs cs : Term n) :=
  branch .zero (SourceBudget.tree k p) Reindex.emptyFrame ctx xs cs .zero .zero

def beginAt (k : Nat) (driver scanner : Program 3) (p ctx xs cs : Term n) :=
  running k driver scanner p .zero (sourceTable k p) .zero (SourceBudget.tree k p)
    .zero Reindex.emptyFrame xs ctx cs .zero

def beginProof (proof : Proof Δ (TreeScan.provesAt scanner (SourceBudget.tree k p) ctx))
    (sizeOk : Proof Δ (WidthScan.valid (SourceBudget.tree k p) .zero))
    (rows : Proof Δ (active k driver (SourceBudget.input k p) .zero (sourceTable k p)
      .zero .zero Reindex.emptyFrame ctx xs cs)) :
    Proof Δ (beginAt k driver scanner p ctx xs cs) := by
  have len := ((mapOne Lists.size (Ledger.emptyObjects (Δ := Δ))).eqTrans sizeNil).symmEq
  have fit := WidthScan.change (.refl _) len sizeOk
  have tail := increase (replaceBound sizeNil.symmEq (.refl _) (withinSelf _)) rows
  exact .conjIntro (Inputs.empty _ _) (.conjIntro (Placement.start _)
    (.conjIntro (.conjLeft (SourceBudget.startFunds _ _ _)) (.conjIntro (Fresh.start k p)
    (.conjIntro (env k driver p) (.conjIntro fit (.conjIntro tail
      (.conjIntro (Store.initial _ _ _ _) proof)))))))

def initialCode (k : Nat) : Program 1 :=
  selectCode.apply₁ (Test.term (rootBranch k (snd (snd (.var 0))) .zero .zero .zero))

def rootEq (k : Nat) (p : Term n) :
    Proof Δ (.eq (.unary (initialCode k) (SourceBudget.input k p))
      (.unary selectCode (rootBranch k p .zero .zero .zero))) := by
  let g := SourceBudget.input k p
  let σ : Fin 1 → Term n := Fin.cases g Fin.elim0
  let shape := rootBranch (n := 1) k (snd (snd (.var 0))) .zero .zero .zero
  have h := Test.termEq (Δ := Δ) σ shape
  simp only [shape,rootBranch,branch,tagged,SourceBudget.tree,Reindex.emptyFrame,Env.packed,
    pair,snd,Term.numeral,Term.subst_zero,Term.subst_binary,Term.subst_unary,Term.subst] at h
  have data := (readRoot (Δ := Δ) k (.unary (SourceBudget.fuel k) p) p).data
  have move := mapTwo .pairCode (Proof.refl (Term.zero (n := n))) (mapOne (SourceBudget.program k) data)
  exact unaryComp selectCode (Test.term shape) σ (h.eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode move (.refl _))))

def opening (k : Nat) (rest decide scanner : Program 3) (p : Term n) :=
  state k (initialCode k) rest decide scanner p .zero (sourceTable k p) .zero
    (SourceBudget.tree k p) .zero Reindex.emptyFrame .zero .zero .zero .zero

def openEmpty (rest decide : Program 3)
    (proof : Proof Δ (TreeScan.provesAt scanner (SourceBudget.tree k p) .zero))
    (sizeOk : Proof Δ (WidthScan.valid (SourceBudget.tree k p) .zero)) :
    Proof Δ (opening k rest decide scanner p) := by
  let driver := driverCode k (initialCode k) rest decide
  exact .conjIntro (beginProof proof sizeOk (Shelf.empty _ _ _ _ _ _ _ _))
    (.conjIntro (SourceLog.initial _ _ _) (.conjIntro (grade k driver p)
      ((Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Queue.initial
        _ _ _).eqTrans (rootEq k p))))

def zf (rest decide : Program 3) (ok : Proof Δ (.eq (.unary (Theory.refute 0) p) .one)) :
    Proof Δ (opening 0 rest decide Replace.scanner p) := by
  have checked := Theory.Compile.refutationValid 0 ok
  exact openEmpty rest decide (.conjLeft checked) (.conjRight checked)

def zfInPRA (rest decide : Program 3) : Proof (n := 0) []
    (.all (.imp (.eq (.unary (Theory.refute 0) (.var 0)) .one)
      (opening 0 rest decide Replace.scanner (.var 0)))) :=
  .allIntro (.impIntro (zf rest decide assumeEq))

end Seed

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
