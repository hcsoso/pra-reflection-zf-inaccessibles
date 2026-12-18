import TimeTravelZF.BoundarySupplyPositive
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

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace Positive
open Theory.Compile Aux.Boundary
variable {body : Term n}

def opened (k : Nat) (body x w pc l : Term n) :=
  let ctx := bookContext k (n := n)
  let xs := TreeScan.push x (singleton k body)
  let v := Cert.Vault.witnessValue ctx xs (matrix k)
  let frame := Env.extended false w (TreeScan.lhs v)
  Formula.conj (.eq v (witness k body))
    (.conj (.eq (.binary objectAt frame .zero) (.numeral k))
    (.conj (.eq (TreeScan.rhs v) body)
      (.eq (.unary structuralControl (Reindex.control 6 (matrix k) ctx l pc w xs))
        (Reindex.child l pc (Env.extended false w (.numeral k)) (TreeScan.push body xs)))))

def openBook (k : Nat) (body x w pc l : Term n) :
    Proof Δ (opened k body x w pc l) := by
  let ctx := bookContext k (n := n)
  let xs := TreeScan.push x (singleton k body)
  let v := Cert.Vault.witnessValue ctx xs (matrix k)
  have eq := currentValue (Δ := Δ) k body x
  have data := components eq
  have first := Proof.conjLeft (Env.objectReads (Δ := Δ) w (TreeScan.lhs v) .zero)
  have step := Cert.Vault.witnessEq (Δ := Δ) (matrix k) ctx l pc w xs
  exact .conjIntro eq (.conjIntro (first.eqTrans (.conjLeft data))
    (.conjIntro (.conjRight data) (step.eqTrans (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (mapTwo (extendFrame false) (.refl _) (.conjLeft data))
        (mapTwo .nodeCode (.conjRight data) (.refl _)))))))

def openInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all
      (.conj (.eq (Cert.Vault.witnessValue (Theory.Compile.base k) (singleton k (.var 4)) (matrix k))
          (witness k (.var 4)))
        (opened k (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  exact .conjIntro (saved _ _) (openBook _ _ _ _ _ _)

end Positive
end Mobile
end Stage
end Directory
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
