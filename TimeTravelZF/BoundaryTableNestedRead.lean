import TimeTravelZF.BoundaryTableNestedBuild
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

def pageAt (k : Nat) (N p v table log f x t r w m u l A B c C D : Term n) :=
  Formula.conj (ByTable.holds N table (snapshot k p v) log f x t r w m)
    (.conj (ChoiceBatch.linked k N p v (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D)
      (pinRule t u))

def recovered (k : Nat) (N table p v log bound y f x z : Term n) :=
  let pkt := fst z
  let t := noteAt pkt
  let r := refAt pkt
  let w := Annotation.frame t
  let m := images pkt
  let src := sourceF r
  Formula.conj (ByTable.caller N table (snapshot k p v) log src x t r w m f y (Env.obj y))
    (.conj (Internal.lower bound (.unary .succ (Links.number r)))
      (.conj (.eq (fst (fst (snd (snd z)))) (.unary .succ (snd (snd (fst (snd z))))))
        (pageAt k N p v table log src x t r w m
          (fst (fst (snd z))) (fst (snd (fst (snd z)))) (snd (snd (fst (snd z))))
          (fst (fst (snd (snd z)))) (snd (fst (snd (snd z))))
          (fst (snd (snd (snd z)))) (snd (snd (snd (snd z)))))))

def denial (old : Proof Δ (tree k N table p v (snapshot k p v) log bound y (Exit.neg f) x c)) :
    Proof Δ (recovered k N table p v log bound y f x (Cert.pointer c)) := by
  have row := take (Parametric.active old)
  have tag := headEq (Δ := Δ) (.numeral 8) f
  have info := Proof.impElim (Proof.conjRight row) tag
  have base := ByTable.take (Proof.conjLeft row)
  have caller := Proof.impElim (ByTable.transfer (.refl _) (.refl _) (tailEq (.numeral 8) f) base) tag
  exact .conjIntro caller (.conjIntro (.conjLeft info)
    (.conjIntro (.conjLeft (.conjRight info))
      (.conjIntro (.conjLeft caller) (.conjIntro (.conjLeft (.conjRight (.conjRight info)))
        (.conjLeft (.conjRight (.conjRight (.conjRight info))))))))

def surplus (old : Proof Δ (tree k N table p v (snapshot k p v) log bound y (Exit.neg f) x c)) :
    let z := Cert.pointer c
    Proof Δ (Internal.lower (snd (fst (snd (snd z))))
      (.unary .succ (required (sourceF (refAt (fst z)))))) := by
  have row := take (Parametric.active old)
  have info := Proof.impElim (Proof.conjRight row) (headEq (.numeral 8) f)
  exact .conjRight (.conjRight (.conjRight (.conjRight info)))

def leftChild (old : Proof Δ (tree k N table p v (snapshot k p v) log bound y
      (tagTerm 9 (pair (Exit.neg f) g)) x c)) :
    Proof Δ (recovered k N table p v log bound y f (lhs x) (Cert.pointer (lhs c))) := by
  have left := Proof.conjLeft (Proof.conjRight (Parametric.split old))
  exact denial (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) left)

def rightChild (old : Proof Δ (tree k N table p v (snapshot k p v) log bound y
      (tagTerm 9 (pair g (Exit.neg f))) x c)) :
    Proof Δ (recovered k N table p v log bound y f (rhs x) (Cert.pointer (rhs c))) := by
  have right := Proof.conjRight (Proof.conjRight (Parametric.split old))
  exact denial (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) right)

def underBinders (old : Proof Δ (tree k N table p v (snapshot k p v) log bound y
      (tagTerm 10 (tagTerm 11 (tagTerm 9 (pair (Exit.neg f) g)))) x c)) :
    let Y := Env.extended true (Env.extended false y (lhs x)) (lhs (rhs x))
    Proof Δ (recovered k N table p v log bound Y f (lhs (rhs (rhs x))) (Cert.pointer (lhs (lhs (lhs c))))) := by
  have obj := Proof.conjRight (Proof.conjRight (Parametric.object old))
  exact leftChild (Proof.conjRight (Parametric.number obj))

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
