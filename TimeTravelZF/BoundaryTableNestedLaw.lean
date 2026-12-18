import TimeTravelZF.BoundaryTableNestedRead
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

def leftChildLaw (k : Nat) (N table p v log bound y f g x c : Term n) :=
  Formula.imp (tree k N table p v (snapshot k p v) log bound y (tagTerm 9 (pair (Exit.neg f) g)) x c)
    (recovered k N table p v log bound y f (lhs x) (Cert.pointer (lhs c)))

def leftChildInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (leftChildLaw k
      (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (leftChild (.logical (.premise .zero)))

def rightChildLaw (k : Nat) (N table p v log bound y f g x c : Term n) :=
  Formula.imp (tree k N table p v (snapshot k p v) log bound y (tagTerm 9 (pair g (Exit.neg f))) x c)
    (recovered k N table p v log bound y f (rhs x) (Cert.pointer (rhs c)))

def rightChildInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (rightChildLaw k
      (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (rightChild (.logical (.premise .zero)))

def underBindersLaw (k : Nat) (N table p v log bound y f g x c : Term n) :=
  Formula.imp (tree k N table p v (snapshot k p v) log bound y (tagTerm 10 (tagTerm 11 (tagTerm 9 (pair (Exit.neg f) g)))) x c)
    (recovered k N table p v log bound (Env.extended true (Env.extended false y (lhs x)) (lhs (rhs x))) f (lhs (rhs (rhs x))) (Cert.pointer (lhs (lhs (lhs c)))))

def underBindersInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (underBindersLaw k
      (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (underBinders (.logical (.premise .zero)))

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
