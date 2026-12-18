import TimeTravelZF.BoundaryTableNestedRule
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

def inputs : Arguments 2 12 :=
  let readL := fun x : Program 2 => leftCode.apply₁ x
  let readR := fun x : Program 2 => rightCode.apply₁ x
  let item : Program 2 := .proj 0
  let base : Program 2 := .proj 1
  let b1 := readR base
  let b2 := readR b1
  let b3 := readR b2
  let b4 := readR b3
  .cons (readL base) (.cons (readL (readL b1)) (.cons (readL (readR (readL b1))) (.cons (readR (readR (readL b1))) (.cons (readL b2) (.cons (readL (readL b3)) (.cons (readR (readL b3)) (.cons (readL b4) (.cons (readR b4) (.cons (readL item) (.cons (readL (readR item)) (.cons (readR (readR item)) (.nil))))))))))))

def test (k : Nat) : Program 2 := .comp (Inputs.Test.code (template k)) inputs
def world (table p b : Term n) := pair table (pair p b)
def config (N table p b s log bound y q : Term n) :=
  baseAt N (world table p b) s (pair log bound) y q

private def left {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) (fst x)) := unaryComp .leftCode _ ys e
private def right {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) (snd x)) := unaryComp .rightCode _ ys e
private def readLeft {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) x) := (left e).eqTrans (pairFields.left _ _)
private def readRight {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) y) := (right e).eqTrans (pairFields.right _ _)

def equation (k : Nat) (N table p b s log bound y q f x z : Term n) :
    Proof Δ (.eq (.binary (test k) (pair f (pair x z)) (config N table p b s log bound y q))
      (.app (Inputs.Test.code (template k)) (args N table p b s log bound y q f x z))) := by
  let ys := Inputs.args (config N table p b s log bound y q) f x z
  have item : Proof Δ (.eq (.app (.proj 0) ys) (pair f (pair x z))) := .equation (.proj 0 ys)
  have base : Proof Δ (.eq (.app (.proj 1) ys) (config N table p b s log bound y q)) := .equation (.proj 1 ys)
  have b1 := readRight base
  have b2 := readRight b1
  have b3 := readRight b2
  have b4 := readRight b3
  refine Proof.replaceArgs (f := Inputs.Test.code (template k)) (xs := argumentTerms ys inputs)
    (ys := args N table p b s log bound y q f x z) (.equation (.comp _ inputs ys)) ?_
  exact consEq (readLeft base) (consEq (readLeft (readLeft b1)) (consEq (readLeft (readRight (readLeft b1))) (consEq (readRight (readRight (readLeft b1))) (consEq (readLeft b2) (consEq (readLeft (readLeft b3)) (consEq (readRight (readLeft b3)) (consEq (readLeft b4) (consEq (readRight b4) (consEq (readLeft item) (consEq (readLeft (readRight item)) (consEq (readRight (readRight item)) (fun i => Fin.elim0 i))))))))))))

def give (ok : Proof Δ (rule k N table p b s log bound y q f x z)) :
    Proof Δ (Inputs.row (test k) (config N table p b s log bound y q) f x z) := by
  rw [← inst] at ok
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Inputs.Test.correct _ (free _)).give ok)

def take (ok : Proof Δ (Inputs.row (test k) (config N table p b s log bound y q) f x z)) :
    Proof Δ (rule k N table p b s log bound y q f x z) := by
  have h := (Inputs.Test.correct _ (free k)).take
    ((equation _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans ok)
  rw [inst] at h
  exact h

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
