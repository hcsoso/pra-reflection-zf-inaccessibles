import TimeTravelZF.BoundarySupplyMobileRoot
import TimeTravelZF.LinkVaultWitness
import TimeTravelZF.TotalRead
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

def matrix (k : Nat) : Term n := ClosedUse.form (tower (localCollect 0) k)
def witness (k : Nat) (body : Term n) := tagTerm 3 (pair (.numeral k) body)
def singleton (k : Nat) (body : Term n) := TreeScan.push (witness k body) .zero

def quoted (k : Nat) :
    Proof Δ (.eq (ClosedUse.form (hypothesis k)) (tagTerm 10 (matrix k))) :=
  fixedEq 10 (p := Source.Quote.form (tower (localCollect 0) k))
    (xs := Fin.cases .zero (Fin.cases .zero Fin.elim0)) (.refl _)

def notDenied (k : Nat) :
    Proof Δ (Formula.eq (neg (asserted k)) (ClosedUse.form (hypothesis k))).neg := by
  apply Proof.impIntro
  apply Proof.impElim (PRA.under _ (existential k))
  exact (Ledger.headEqOf (Proof.symmEq (assumeEq (a := neg (asserted k))))).eqTrans (headEq _ _)

def saved (k : Nat) (body : Term n) :
    Proof Δ (.eq (Cert.Vault.witnessValue (Theory.Compile.base k) (singleton k body) (matrix k))
      (witness k body)) :=
  (mapThree Aux.Replay.Numeric.readSlot (.refl (Theory.Compile.base k)) (.refl (singleton k body)) (quoted k).symmEq).eqTrans
    (Exit.getEq (Exit.newest _ _ _ _))

def currentValue (k : Nat) (body x : Term n) :
    Proof Δ (.eq (Cert.Vault.witnessValue (bookContext k) (TreeScan.push x (singleton k body)) (matrix k))
      (witness k body)) :=
  (mapThree Aux.Replay.Numeric.readSlot (.refl (bookContext k)) (.refl (TreeScan.push x (singleton k body))) (quoted k).symmEq).eqTrans
    (Exit.getEq (Exit.older x (notDenied k) (Exit.newest _ _ _ _)))

def components (eq : Proof Δ (.eq t (witness k body))) :
    Proof Δ (.conj (.eq (TreeScan.lhs t) (.numeral k)) (.eq (TreeScan.rhs t) body)) := by
  have data := (mapOne .rightCode (mapOne .pred eq))
  exact .conjIntro ((mapOne .leftCode data).eqTrans (ProofTree.leftField 3 _ _))
    ((mapOne .rightCode data).eqTrans (ProofTree.rightField 3 _ _))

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
