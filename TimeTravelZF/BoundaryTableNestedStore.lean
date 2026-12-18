import TimeTravelZF.BoundaryTableNestedResume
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

variable {shelf : Term n}
namespace Store

def frameOf (a : Term n) := snd (snd (snd (snd (fst (snd (snd a))))))
def pageOf (a : Term n) := fst (snd (snd (snd a)))
def ctxOf (a : Term n) := fst (snd (pageOf a))
def xsOf (a : Term n) := fst (snd (snd (pageOf a)))

def condition (k : Nat) (N table p log shelf j : Term n) :=
  let a := Env.get log j
  Formula.conj (Inputs.inRange p (Saved.index a))
    (valid k N table p (Saved.board p log j) log j (frameOf a) (ctxOf a) (xsOf a) (Env.get shelf j))

def schema (k : Nat) : Formula 6 := condition k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def values (N table p log shelf j : Term n) : Fin 6 → Term n :=
  Fin.cases N (Fin.cases table (Fin.cases p (Fin.cases log (Fin.cases shelf (Fin.cases j Fin.elim0)))))

theorem free (k : Nat) : QuantifierFree (schema k) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))

set_option maxHeartbeats 1200000 in
theorem inst (k : Nat) (N table p log shelf j : Term n) :
    (schema k).subst (values N table p log shelf j) = condition k N table p log shelf j := by
  simp only [schema,condition,Inputs.inRange,Internal.lower,valid,Parametric.Checked.checks,
    Inputs.aligned,Inputs.passes,bad,Inputs.bundle,ProofTree.Context.base,ProofTree.config,
    Nested.world,snapshot,archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,
    mapped,indices,width,parts,controls,Saved.board,Saved.index,Travel.stamp,Env.get,
    frameOf,ctxOf,xsOf,pageOf,size,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst]
  rfl

def params (N p s log w : Term n) := pair (ProofTree.config N p s log) w
def fields : Arguments 2 6 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let b := L (.proj 1)
  .cons (L b) (.cons (L (R b)) (.cons (L (R (R b))) (.cons (R (R (R b)))
    (.cons (R (.proj 1)) (.cons (.proj 0) .nil)))))
def test (k : Nat) : Program 2 := .comp (Test.code (schema k)) fields

open Path.Copy (L R)
def testEq (k : Nat) (N p s log w c : Term n) :
    Proof Δ (.eq (.binary (test k) c (params N p s log w))
      (.app (Test.code (schema k)) (values N p s log w c))) := by
  let ts := Path.binaryArgs c (params N p s log w)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params N p s log w)) := .equation (.proj 1 ts)
  have env := Path.Copy.L b
  refine Proof.replaceArgs (f := Test.code (schema k)) (xs := argumentTerms ts fields)
    (ys := values N p s log w c) (.equation (.comp _ fields ts)) ?_
  exact consEq (Path.Copy.L env) (consEq (Path.Copy.L (Path.Copy.R env)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R env))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R env)))
    (consEq (Path.Copy.R b) (consEq a (fun j => Fin.elim0 j))))))


def holds (k : Nat) (N table p log shelf : Term n) :=
  Formula.conj (.eq (size shelf) (size log))
    (Inputs.passes (test k) (size log) (params N table p log shelf))

def read (old : Proof Δ (holds k N table p log shelf)) (hit : Proof Δ (Inputs.inRange log j)) :
    Proof Δ (condition k N table p log shelf j) := by
  rw [← inst]
  exact (Test.correct _ (free k)).take
    ((testEq k _ _ _ _ _ _).symmEq.eqTrans (Inputs.read (.conjRight old) hit))

def build (len : Proof Δ (.eq (size shelf) (size log)))
    (check : ∀ {A : Formula n} {j : Term n}, Proof (A :: Δ) (Inputs.inRange log j) →
      Proof (A :: Δ) (condition k N table p log shelf j)) :
    Proof Δ (holds k N table p log shelf) := by
  refine .conjIntro len (Inputs.certify (.impIntro ?_))
  exact (testEq _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k)).give (by
    rw [inst]
    exact check assumeEq))

end Store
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
