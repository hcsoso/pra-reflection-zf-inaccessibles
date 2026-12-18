import TimeTravelZF.BoundarySupplyMobileReturn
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

/-- Only the position of the desired active entry is needed. -/
def gathered (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots pool a : Term n) :=
  let z := Env.get pool a
  let f := (fst (snd (fst (fst z))))
  let x := (snd (snd (fst (fst z))))
  let t := (fst (fst (snd (fst z))))
  let r := (snd (fst (snd (fst z))))
  let mark := datum (size log) f x t r (fst (snd (snd (fst z))))
    (snd (snd (snd (fst z))))
    (fst (fst (snd z)))
    (fst (snd (fst (snd z))))
    (snd (snd (fst (snd z))))
    (fst (fst (snd (snd z))))
    (snd (fst (snd (snd z))))
    (fst (snd (snd (snd z))))
    (snd (snd (snd (snd z))))
  Stage.ready k driver ledger dir g i table log (Travel.snoc book mark)
    (TreeScan.push (neg f) ctx) (TreeScan.push x deps) (TreeScan.push t ann)
    (TreeScan.push r kids) (TreeScan.push (size book) slots)

def takeAt (all : Proof Δ (Stage.ready k driver ledger dir g i table log book ctx deps ann kids slots))
    (old : Proof Δ (live k driver g i table log bound pool))
    (lt : Proof Δ (Inputs.inRange pool a)) : Proof Δ (gathered k driver ledger dir g i table log book ctx deps ann kids slots pool a) := by
  have hit := (Inputs.available lt).eqTrans (mapOne .succ (unpair (Env.get pool a)).symmEq)
  exact gather all old hit

def takeAtLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots bound pool a : Term n) :=
  Formula.imp (Stage.ready k driver ledger dir g i table log book ctx deps ann kids slots)
    (.imp (live k driver g i table log bound pool)
    (.imp (Inputs.inRange pool a)
      (gathered k driver ledger dir g i table log book ctx deps ann kids slots pool a)))

def takeAtLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots bound pool a : Term n) :
    Proof Δ (takeAtLaw k driver ledger dir g i table log book ctx deps ann kids slots bound pool a) := by
  unfold takeAtLaw
  repeat apply Proof.impIntro
  exact takeAt (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (ctx := ctx) (deps := deps) (ann := ann) (kids := kids) (slots := slots) (bound := bound) (pool := pool) (a := a)
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def takeAtInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (takeAtLaw k driver
      (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7)
      (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact takeAtLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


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
