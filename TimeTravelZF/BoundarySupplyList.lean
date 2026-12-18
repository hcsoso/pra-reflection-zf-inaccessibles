import TimeTravelZF.BoundarySupplyDependency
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


def context (N p table log : Term n) := (pair (pair N p) (pair table log))
def datum (j f x t r w m u l A B c C D : Term n) :=
  (pair (pair (pair j (pair f x)) (pair (pair t r) (pair w m))) (pair (pair u (pair l A)) (pair (pair B c) (pair C D))))

def fields : Arguments 2 18 :=
  let readL := fun x : Program 2 => leftCode.apply₁ x
  let readR := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let base : Program 2 := .proj 1
  (.cons (readL (readL base))
    (.cons (readR (readL base))
    (.cons (readL (readR base))
    (.cons (readR (readR base))
    (.cons (readL (readL (readL data)))
    (.cons (readL (readR (readL (readL data))))
    (.cons (readR (readR (readL (readL data))))
    (.cons (readL (readL (readR (readL data))))
    (.cons (readR (readL (readR (readL data))))
    (.cons (readL (readR (readR (readL data))))
    (.cons (readR (readR (readR (readL data))))
    (.cons (readL (readL (readR data)))
    (.cons (readL (readR (readL (readR data))))
    (.cons (readR (readR (readL (readR data))))
    (.cons (readL (readL (readR (readR data))))
    (.cons (readR (readL (readR (readR data))))
    (.cons (readL (readR (readR (readR data))))
    (.cons (readR (readR (readR (readR data))))
    .nil))))))))))))))))))

def test (k : Nat) : Program 2 := .comp (Inputs.Test.code (pattern k)) fields

private def left {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) (fst x)) := unaryComp .leftCode _ ys e
private def right {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) (snd x)) := unaryComp .rightCode _ ys e
private def readL {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) x) := (left e).eqTrans (pairFields.left _ _)
private def readR {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) y) := (right e).eqTrans (pairFields.right _ _)


set_option maxHeartbeats 1500000 in
def equation (k : Nat) (N p table log j f x t r w m u l A B c C D : Term n) :
    Proof Δ (.eq (.binary (test k) (datum j f x t r w m u l A B c C D) (context N p table log))
      (.app (Inputs.Test.code (pattern k)) (terms N p table log j f x t r w m u l A B c C D))) := by
  let ys := History.args (datum j f x t r w m u l A B c C D) (context N p table log)
  have input : Proof Δ (.eq (.app (.proj 0) ys) (datum j f x t r w m u l A B c C D)) := .equation (.proj 0 ys)
  have head : Proof Δ (.eq (.app (.proj 1) ys) (context N p table log)) := .equation (.proj 1 ys)
  refine Proof.replaceArgs (f := Inputs.Test.code (pattern k)) (xs := argumentTerms ys fields)
    (ys := terms N p table log j f x t r w m u l A B c C D) (.equation (.comp _ fields ys)) ?_
  exact (Annotation.consEq (readL (readL head))
    (Annotation.consEq (readR (readL head))
    (Annotation.consEq (readL (readR head))
    (Annotation.consEq (readR (readR head))
    (Annotation.consEq (readL (readL (readL input)))
    (Annotation.consEq (readL (readR (readL (readL input))))
    (Annotation.consEq (readR (readR (readL (readL input))))
    (Annotation.consEq (readL (readL (readR (readL input))))
    (Annotation.consEq (readR (readL (readR (readL input))))
    (Annotation.consEq (readL (readR (readR (readL input))))
    (Annotation.consEq (readR (readR (readR (readL input))))
    (Annotation.consEq (readL (readL (readR input)))
    (Annotation.consEq (readL (readR (readL (readR input))))
    (Annotation.consEq (readR (readR (readL (readR input))))
    (Annotation.consEq (readL (readL (readR (readR input))))
    (Annotation.consEq (readR (readL (readR (readR input))))
    (Annotation.consEq (readL (readR (readR (readR input))))
    (Annotation.consEq (readR (readR (readR (readR input))))
    (fun i => Fin.elim0 i)))))))))))))))))))

def encode (old : Proof Δ (valid k N p table log j f x t r w m u l A B c C D)) :
    Proof Δ (Entries.valid (test k) (context N p table log) (datum j f x t r w m u l A B c C D)) := by
  rw [← instantiate] at old
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Inputs.Test.correct _ (free _)).give old)

def decode (old : Proof Δ (Entries.valid (test k) (context N p table log) (datum j f x t r w m u l A B c C D))) :
    Proof Δ (valid k N p table log j f x t r w m u l A B c C D) := by
  rw [← instantiate]
  exact (Inputs.Test.correct _ (free _)).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans old)

def unpair (row : Term n) :
    Proof Δ (.eq (datum (fst (fst (fst row)))
      (fst (snd (fst (fst row))))
      (snd (snd (fst (fst row))))
      (fst (fst (snd (fst row))))
      (snd (fst (snd (fst row))))
      (fst (snd (snd (fst row))))
      (snd (snd (snd (fst row))))
      (fst (fst (snd row)))
      (fst (snd (fst (snd row))))
      (snd (snd (fst (snd row))))
      (fst (fst (snd (snd row))))
      (snd (fst (snd (snd row))))
      (fst (snd (snd (snd row))))
      (snd (snd (snd (snd row))))) row) :=
  ((mapTwo .pairCode ((mapTwo .pairCode ((mapTwo .pairCode (.refl (fst (fst (fst row))))
    ((mapTwo .pairCode (.refl (fst (snd (fst (fst row)))))
    (.refl (snd (snd (fst (fst row)))))).eqTrans (PairRange.allPairs (snd (fst (fst row)))))).eqTrans (PairRange.allPairs (fst (fst row))))
    ((mapTwo .pairCode ((mapTwo .pairCode (.refl (fst (fst (snd (fst row)))))
    (.refl (snd (fst (snd (fst row)))))).eqTrans (PairRange.allPairs (fst (snd (fst row)))))
    ((mapTwo .pairCode (.refl (fst (snd (snd (fst row)))))
    (.refl (snd (snd (snd (fst row)))))).eqTrans (PairRange.allPairs (snd (snd (fst row)))))).eqTrans (PairRange.allPairs (snd (fst row))))).eqTrans (PairRange.allPairs (fst row)))
    ((mapTwo .pairCode ((mapTwo .pairCode (.refl (fst (fst (snd row))))
    ((mapTwo .pairCode (.refl (fst (snd (fst (snd row)))))
    (.refl (snd (snd (fst (snd row)))))).eqTrans (PairRange.allPairs (snd (fst (snd row)))))).eqTrans (PairRange.allPairs (fst (snd row))))
    ((mapTwo .pairCode ((mapTwo .pairCode (.refl (fst (fst (snd (snd row)))))
    (.refl (snd (fst (snd (snd row)))))).eqTrans (PairRange.allPairs (fst (snd (snd row)))))
    ((mapTwo .pairCode (.refl (fst (snd (snd (snd row)))))
    (.refl (snd (snd (snd (snd row)))))).eqTrans (PairRange.allPairs (snd (snd (snd row)))))).eqTrans (PairRange.allPairs (snd (snd row))))).eqTrans (PairRange.allPairs (snd row)))).eqTrans (PairRange.allPairs row))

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
