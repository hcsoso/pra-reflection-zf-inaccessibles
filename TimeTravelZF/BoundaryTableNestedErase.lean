import TimeTravelZF.BoundaryTableNestedMixed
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
namespace Erase
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (details)

def project (c table : Term n) :=
  TreeScan.node (Cert.header (form c) (proofAt c) (owner c) (fst (Cert.pointer c)))
    (.ternary .readTable c table (lhs c)) (.ternary .readTable c table (rhs c))

def step : Program 3 := Test.term (project (.var 0) (.var 1))
def run (c : Term n) := Term.binary (paramCourse step) c .zero

def equation (c table : Term n) :
    Proof Δ (.eq (.ternary step c table .zero) (project c table)) := by
  have e := Test.termEq (Δ := Δ) (TreeScan.input c table .zero) (project (.var 0) (.var 1))
  refine e.eqTrans ?_
  simp only [project,TreeScan.node,Cert.header,form,proofAt,owner,Cert.pointer,details,
    lhs,rhs,hd,tl,pair,fst,snd,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst]
  exact .refl _

def runEq (ok : Proof Δ (tree k N table p b s log bound y f x c)) :
    Proof Δ (.eq (run c) (TreeScan.node (Cert.header f x y (fst (Cert.pointer c)))
      (run (lhs c)) (run (rhs c)))) := by
  have shape := Proof.conjLeft ok
  have head := (mapOne .leftCode (mapOne .pred shape)).eqTrans (headEq _ _)
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  refine (courseEquation step c .zero).eqTrans ((equation c _).eqTrans ?_)
  exact mapTwo .nodeCode (mapTwo .pairCode (Annotation.head head) (mapTwo .pairCode
    (Annotation.head (Annotation.tail head)) (mapTwo .pairCode (Parametric.ownerEq ok) (.refl _))))
    (mapTwo .pairCode (paramRead step .zero left) (paramRead step .zero right))

def packetAt (ok : Proof Δ (tree k N table p b s log bound y f x c)) :
    Proof Δ (.eq (Cert.pointer (run c)) (fst (Cert.pointer c))) :=
  (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .leftCode
    (mapOne .pred (runEq ok)))))).eqTrans (ProofTree.packetEq _ _ _ _ _ _)

end Erase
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
