import TimeTravelZF.BoundaryTableNestedProgram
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
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

def compute (v q : Term n) (ok : Proof Δ (archived k N table p b log bound y f x c)) :
    Proof Δ (.eq (run k v q c) (assemble k v q f x y (Cert.pointer c)
      (run k v q (lhs c)) (run k v q (rhs c)))) := by
  let σ := TreeScan.input c (.binary (paramTable (step k)) c (pair v q)) (pair v q)
  let terms := fun i => Test.term (sources i)
  let args := slotsAt v q f x y (Cert.pointer c) (run k v q (lhs c)) (run k v q (rhs c))
  have shape := Proof.conjLeft ok
  have head := (mapOne .leftCode (mapOne .pred shape)).eqTrans (headEq _ _)
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have parts : ∀ i, Proof Δ (.eq (argumentTerms σ (Test.pack terms) i) (args i)) := by
    intro i
    rw [Test.unpack]
    refine Proof.eqTrans (Test.termEq σ (sources i)) ?_
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i =>
      Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i =>
      Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.elim0 i) i) i) i) i) i) i) i) i
    all_goals simp only [sources,slotsAt,form,proofAt,owner,Cert.pointer,details,lhs,rhs,
      hd,tl,fst,snd,Term.subst_ternary,Term.subst_unary,Term.subst,Fin.cases_zero,Fin.cases_succ]
    · exact pairFields.left _ _
    · exact pairFields.right _ _
    · exact Annotation.head head
    · exact Annotation.head (Annotation.tail head)
    · exact Parametric.ownerEq ok
    · exact .refl _
    · exact paramRead (step k) (pair v q) left
    · exact paramRead (step k) (pair v q) right
  have inst := Test.termEq (Δ := Δ) args (blueprint k)
  unfold args at inst
  rw [substitute] at inst
  exact (courseEquation (step k) c (pair v q)).eqTrans
    ((Proof.replaceArgs (f := Test.term (blueprint k))
      (.equation (.comp _ (Test.pack terms) σ)) parts).eqTrans inst)

end Right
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
