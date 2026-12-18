import TimeTravelZF.BoundaryTableNestedErase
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

def claim (k : Nat) (N table p b s log bound c : Term n) :=
  Formula.imp (tree k N table p b s log bound (owner c) (form c) (proofAt c) c)
    (Parametric.valid ByTable.testAt N table s log (owner c) (form c) (proofAt c) (run c))

def schema (k : Nat) : Formula 8 := claim k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
def values := @Parametric.Transport.values n

theorem free (k : Nat) : QuantifierFree (schema k) :=
  .imp (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))

theorem inst (k : Nat) (N table p b s log bound c : Term n) :
    (schema k).subst (values N table p b s log bound c) = claim k N table p b s log bound c := by
  simp only [schema,claim,tree,Nested.world,owner,form,proofAt,Parametric.valid,child,ProofTree.stamp,
    Cert.header,Cert.pointer,details,TreeScan.node,run,Parametric.value,ProofTree.config,lhs,rhs,hd,tl,
    pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def params (N p s log q dst nextLog : Term n) := pair (ProofTree.config N p s log) (pair q (pair dst nextLog))
def fields : Arguments 2 8 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b := L (.proj 1)
  let e := R (.proj 1)
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (R (R (R b)))
    (.cons (L e) (.cons (L (R e)) (.cons (R (R e)) (.cons (.proj 0) .nil)))))))
def test (k : Nat) : Program 2 := .comp (Test.code (schema k)) fields
def below (k : Nat) (N p s log q dst nextLog i : Term n) :=
  Inputs.passes (test k) i (params N p s log q dst nextLog)

open Path.Copy (L R)
def testEq (k : Nat) (N p s log q dst nextLog c : Term n) :
    Proof Δ (.eq (.binary (test k) c (params N p s log q dst nextLog))
      (.app (Test.code (schema k)) (values N p s log q dst nextLog c))) := by
  let ts := Path.binaryArgs c (params N p s log q dst nextLog)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params N p s log q dst nextLog)) := .equation (.proj 1 ts)
  have env := Path.Copy.L b
  refine Proof.replaceArgs (f := Test.code (schema k)) (xs := argumentTerms ts fields)
    (ys := values N p s log q dst nextLog c) (.equation (.comp _ fields ts)) ?_
  exact consEq (Path.Copy.L env) (consEq (Path.Copy.L (Path.Copy.R env)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R env))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R env)))
    (consEq (Path.Copy.L (Path.Copy.R b)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R b))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R b))) (consEq a (fun j => Fin.elim0 j))))))))


def earlier (ih : Proof Δ (below k N table p b s log bound i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c)))
    (old : Proof Δ (tree k N table p b s log bound y f x c)) :
    Proof Δ (Parametric.valid ByTable.testAt N table s log y f x (run c)) := by
  have law := (Test.correct _ (free k)).take
    ((testEq k N table p b s log bound c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  have hdr := (mapOne .leftCode (mapOne .pred (Proof.conjLeft old))).eqTrans (headEq _ _)
  exact Parametric.relabel (Parametric.ownerEq old) (Annotation.head hdr)
    (Annotation.head (Annotation.tail hdr)) (.impElim law (Parametric.canonical old))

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
