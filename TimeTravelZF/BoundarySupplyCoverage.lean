import TimeTravelZF.BoundarySupplyScopeRoot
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

/-- Each array uses the same list of physical indices. -/
inductive Column where
  | payload | annotation | reference

def field (col : Column) (z : Term n) :=
  match col with
  | .payload => snd (snd (fst (fst z)))
  | .annotation => fst (fst (snd (fst z)))
  | .reference => snd (fst (snd (fst z)))

def verifies (col : Column) (book j f x i : Term n) :=
  let z := Env.get book i
  Formula.conj (Travel.slot book i z)
    (.conj (.eq (fst (fst (fst z))) j)
    (.conj (.eq (fst (snd (fst (fst z)))) f) (.eq (field col z) x)))

def rule (col : Column) (book j f x i : Term n) :=
  Formula.imp (.eq (hd f) (.numeral 8)) (verifies col book j (tl f) x i)

def schema (col : Column) : Formula 5 := rule col (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
theorem free (col : Column) : QuantifierFree (schema col) :=
  .imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))

theorem inst (col : Column) (book j f x i : Term n) :
    (schema col).subst (Links.values book j f x i) = rule col book j f x i := by
  cases col <;> simp only [schema,Links.values,rule,verifies,field,Travel.slot,Env.get,
    hd,tl,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.numeral,
    Term.subst_zero,Term.subst,Fin.cases_zero] <;> rfl

def test (col : Column) : Program 2 := .comp (Inputs.Test.code (schema col)) Links.fields

variable {col : Column}

def testEq (col : Column) (log j f t r : Term n) :
    Proof Δ (.eq (.binary (test col) (pair f (pair t r)) (pair log j))
      (.app (Inputs.Test.code (schema col)) (Links.values log j f t r))) := by
  let ys := History.args (pair f (pair t r)) (pair log j)
  have data : Proof Δ (.eq (.app (.proj 0) ys) (pair f (pair t r))) := .equation (.proj 0 ys)
  have base : Proof Δ (.eq (.app (.proj 1) ys) (pair log j)) := .equation (.proj 1 ys)
  have info := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Inputs.Test.code (schema col)) (xs := argumentTerms ys Links.fields)
    (ys := Links.values log j f t r) (.equation (.comp _ Links.fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys base).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys base).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i)))))

def encode (h : Proof Δ (rule col log j f t r)) :
    Proof Δ (Inputs.row (test col) (pair log j) f t r) := by
  rw [← inst] at h
  exact (testEq col _ _ _ _ _).eqTrans ((Inputs.Test.correct _ (free col)).give h)

def decode (h : Proof Δ (Inputs.row (test col) (pair log j) f t r)) : Proof Δ (rule col log j f t r) := by
  rw [← inst]
  exact (Inputs.Test.correct _ (free col)).take ((testEq col _ _ _ _ _).symmEq.eqTrans h)


def covers (book j ctx deps ann kids slots : Term n) :=
  Formula.conj (Inputs.aligned (test .payload) (pair book j) ctx deps slots)
    (.conj (Inputs.aligned (test .annotation) (pair book j) ctx ann slots)
      (Inputs.aligned (test .reference) (pair book j) ctx kids slots))

end Coverage
end Scope
end Dependencies
end Saved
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
