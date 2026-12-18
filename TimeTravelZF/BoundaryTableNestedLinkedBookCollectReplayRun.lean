import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplayClash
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

namespace Replay
variable {next : Term n}

namespace Clash
variable {fallback : Program 3}

def tick (k : Nat) : Program 3 := Test.term (updateAt k (fst (.var 2)) (.var 1))

def runCode (k : Nat) := Program.recNat (.rightCode) (tick k)

def rowAt (k : Nat) (i b : Term n) := Term.binary (runCode k) i b

def start (k : Nat) (a t : Term n) :
    Proof Δ (.eq (rowAt k .zero (pair a t)) t) :=
  (recBase (pair a t) .rightCode (tick k)).eqTrans (pairFields.right a t)

def stepEq (k : Nat) (a i t : Term n) :
    Proof Δ (.eq (rowAt k (.unary .succ i) (pair a t))
      (updateAt k a (rowAt k i (pair a t)))) := by
  let old := rowAt k i (pair a t)
  let σ := Generate.triple i old (pair a t)
  have r := Test.termEq (Δ := Δ) σ (updateAt k (fst (.var 2)) (.var 1))
  simp only [updateSubst,fst,Term.subst_unary,Term.subst] at r
  exact (recStep i (pair a t) .rightCode (tick k)).eqTrans
    (r.eqTrans (mapTwo .pairCode (.refl _) (mapThree (Control.execute true k) (.refl _) (.refl _)
      (by
        have arg : Proof Δ (.eq (fst (pair a t)) a) := pairFields.left _ _
        have lifted := mapOne (Launch.parameter k (SourceBudget.fuel k)) arg
        exact (Launch.parameterEq _ _ _).symmEq.eqTrans (lifted.eqTrans (Launch.parameterEq _ _ _))))))

def gate (k : Nat) (scanner : Program 3) : Formula 2 :=
  applies scanner (rowAt k (.var 0) (.var 1))

def tests (k : Nat) (scanner : Program 3) (a t i : Term n) :=
  Inputs.passes (Test.code (gate k scanner)) i (pair a t)

def latest (ok : Proof Δ (tests k scanner a t (.unary .succ i))) :
    Proof Δ (applies scanner (rowAt k i (pair a t))) := by
  let σ : Fin 2 → Term n := Fin.cases i (Fin.cases (pair a t) Fin.elim0)
  have inst : (gate k scanner).subst σ = applies scanner (rowAt k i (pair a t)) := by
    unfold gate
    rw [appliesSubst]
    simp only [rowAt,Term.subst_binary,Term.subst]
    rfl
  rw [← inst]
  have free : QuantifierFree (gate k scanner) :=
    .conj (.conj (.eq _ _) (.eq _ _)) (.imp (.eq _ _) .falsum)
  exact (Test.correct σ free).take (Inputs.lastTest ok)

def claim (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table t j : Term n) :=
  let E := Service.emitAt k rest
  let D := Service.update k fallback
  Formula.imp (state k init E D scanner a i table t) (.imp (tests k scanner a t j)
    (state k init E D scanner a (Travel.plus i j) table (rowAt k j (pair a t))))

def progress (ih : Proof Δ (claim k init rest fallback scanner a i table t j)) :
    Proof Δ (claim k init rest fallback scanner a i table t (.unary .succ j)) := by
  let A := state k init (Service.emitAt k rest) (Service.update k fallback) scanner a i table t
  let B := tests k scanner a t (.unary .succ j)
  have checked : Proof (B :: A :: Δ) B := assumeEq
  have prev := Proof.impElim (.impElim (PRA.under B (PRA.under A ih))
    (.logical (.premise (.succ .zero)))) (Inputs.previous checked)
  exact .impIntro (.impIntro (change (addSucc i j).symmEq (stepEq k a j t).symmEq
    (advance prev (latest checked))))

end Clash
end Replay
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
