import TimeTravelZF.BoundaryTableNestedReturnCode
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

namespace ReturnCode

def carry (src₀ p b log pc w c j l y : Term n) :=
  (pair src₀ (pair p (pair b (pair log (pair pc (pair w (pair c (pair j (pair l y)))))))))

def selectors : Arguments 2 12 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  (.cons (.proj 0)
    (.cons (L (R (R (R (R (R (R (R (R (.proj 1))))))))))
    (.cons (L (R (R (R (R (.proj 1))))))
    (.cons (L (R (R (R (.proj 1)))))
    (.cons (L (R (R (R (R (R (R (R (R (R (.proj 1)))))))))))
    (.cons (L (R (R (R (R (R (R (R (R (R (R (.proj 1))))))))))))
    (.cons (L (R (R (R (R (R (R (R (R (R (R (R (.proj 1)))))))))))))
    (.cons (L (R (R (R (R (R (R (R (R (R (R (R (R (.proj 1))))))))))))))
    (.cons (L (R (R (R (R (R (R (R (R (R (R (R (R (R (.proj 1)))))))))))))))
    (.cons (L (R (R (R (R (R (R (R (R (R (R (R (R (R (R (.proj 1))))))))))))))))
    (.cons (L (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (.proj 1)))))))))))))))))
    (.cons (L (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (.proj 1))))))))))))))))))
    .nil))))))))))))

def program (k : Nat) : Program 2 := .comp (Test.term (template k)) selectors

def packed (last third second₀ first₀ x call label src₀ p b log pc w c j l y : Term n) :=
  tagged 14 (pair last (pair third (pair second₀ (pair first₀ (pair x (pair call
    (pair label (carry src₀ p b log pc w c j l y))))))))

def unpackAt (schema : Term 12) (g src₀ first₀ second₀ p b log pc w c j l last third x call label y : Term n) :
    Proof Δ (.eq (.binary (.comp (Test.term schema) selectors) g (packed last third second₀ first₀ x call label src₀ p b log pc w c j l y))
      (.app (Test.term schema) (slots g src₀ first₀ second₀ p b log pc w c j l))) := by
  let q := packed last third second₀ first₀ x call label src₀ p b log pc w c j l y
  let σ := Path.binaryArgs g q
  have q₀ : Proof Δ (.eq (.app (.proj 1) σ) q) := .equation (.proj 1 σ)
  refine Proof.replaceArgs (f := Test.term schema) (xs := argumentTerms σ selectors)
    (.equation (.comp _ selectors σ)) ?_
  have r1 := Path.Copy.R q₀
  have r2 := Path.Copy.R r1
  have r3 := Path.Copy.R r2
  have r4 := Path.Copy.R r3
  have r5 := Path.Copy.R r4
  have r6 := Path.Copy.R r5
  have r7 := Path.Copy.R r6
  have r8 := Path.Copy.R r7
  have r9 := Path.Copy.R r8
  have r10 := Path.Copy.R r9
  have r11 := Path.Copy.R r10
  have r12 := Path.Copy.R r11
  have r13 := Path.Copy.R r12
  have r14 := Path.Copy.R r13
  have r15 := Path.Copy.R r14
  have r16 := Path.Copy.R r15
  exact consEq (.equation (.proj 0 σ))
    (consEq (Path.Copy.L r8)
    (consEq (Path.Copy.L r4)
    (consEq (Path.Copy.L r3)
    (consEq (Path.Copy.L r9)
    (consEq (Path.Copy.L r10)
    (consEq (Path.Copy.L r11)
    (consEq (Path.Copy.L r12)
    (consEq (Path.Copy.L r13)
    (consEq (Path.Copy.L r14)
    (consEq (Path.Copy.L r15)
    (consEq (Path.Copy.L r16)
    (fun i => Fin.elim0 i))))))))))))

def equation (k : Nat) (g src₀ first₀ second₀ p b log pc w c j l last third x call label y : Term n) :
    Proof Δ (.eq (.binary (program k) g (packed last third second₀ first₀ x call label src₀ p b log pc w c j l y))
      (build k g src₀ first₀ second₀ p b log pc w c j l)) := by
  have e := Test.termEq (Δ := Δ) (slots g src₀ first₀ second₀ p b log pc w c j l) (template k)
  rw [inst] at e
  exact (unpackAt (template k) g src₀ first₀ second₀ p b log pc w c j l last third x call label y).eqTrans e

def direct (k : Nat) : Program 2 := .comp (Test.term (directTemplate k)) selectors

def directEq (k : Nat) (g src₀ first₀ second₀ v q log pc w c j l last third x call label y : Term n) :
    Proof Δ (.eq (.binary (direct k) g (packed last third second₀ first₀ x call label src₀ v q log pc w c j l y))
      (assembleAt k g src₀ first₀ second₀ v q log pc w c j l)) := by
  have e := Test.termEq (Δ := Δ) (slots g src₀ first₀ second₀ v q log pc w c j l) (directTemplate k)
  rw [directInst] at e
  exact (unpackAt (directTemplate k) g src₀ first₀ second₀ v q log pc w c j l last third x call label y).eqTrans e

end ReturnCode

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
