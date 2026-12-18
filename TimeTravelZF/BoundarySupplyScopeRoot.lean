import TimeTravelZF.BoundarySupplyDispatch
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

open Theory.Compile
open Aux.Boundary

def single : Term n := TreeScan.push .zero .zero

/-- The permanent hypothesis is existential. Its slot cannot be queried
as a denial. The numerical value used here only concerns link checking. -/
def baseLinks (k : Nat) :
    Proof Δ (availableNow .zero (Theory.Compile.base k) single single) := by
  apply Inputs.extend (Inputs.initial _ _)
  apply Links.encode
  apply Proof.impIntro
  let formula : Term n := ClosedUse.form (hypothesis k)
  have raw : Proof Δ (.eq formula (tagTerm 10 (ClosedUse.form (tower (localCollect 0) k)))) :=
    fixedEq 10 (p := Source.Quote.form (tower (localCollect 0) k))
      (xs := Fin.cases .zero (Fin.cases .zero Fin.elim0)) (.refl _)
  have tag := (Ledger.headEqOf raw).eqTrans (headEq _ _)
  exact .absurd (.impElim (Travel.Anchor.distinct 10 8 (by decide))
    ((PRA.under _ tag).symmEq.eqTrans assumeEq))

def rootNote (k : Nat) (rest : Program 3) (p : Term n) :=
  let deps := single (n := n)
  let g := SourceBudget.input (k+1) p
  let cfg := header g
  let row := here (k+1) (SourceBudget.leading rest) g .one
  let u := Prefix.Check.body (k+1) (page (k+1) cfg)
  let j := pivotAt (k+1) cfg
  let v := roof (stampAt (k+1) cfg 2) row.amount row.first
  let w := roof (stampAt (k+1) cfg 3) row.amount row.second
  let pivot := roof (stampAt (k+1) cfg 2) cfg.budget (indices j)
  let note := Annotation.encode row.key row.marker j v w u pivot .zero
    (SourceBudget.leftTree k p) Reindex.emptyFrame deps
  note

def rootRef (k : Nat) : Term n :=
  reference .zero (asserted k) (Theory.Compile.base k) single single

def rootLaw (k : Nat) (rest : Program 3) (p : Term n) :=
  let ctx := Theory.Compile.base k (n := n)
  let note := rootNote k rest p
  let ref := rootRef k (n := n)
  let log := OrdinaryCall.append .zero note ref
  let ledger := Travel.snoc .zero (Ledger.entry (Annotation.page note) ctx (Annotation.deps note) single)
  Formula.imp (.eq (.unary (Theory.refute (k+1)) p) .one)
    (.conj (start k rest p .zero single ctx single single)
    (.conj (Links.History.consistent ledger log)
      (availableNow log (bookContext k) (TreeScan.push note single) (TreeScan.push ref single))))

def rootLawProof (k : Nat) (rest : Program 3) (p : Term n) :
    Proof Δ (rootLaw k rest p) := by
  let note := rootNote k rest p
  have live := baseLinks (Δ := Δ) k
  have hist := extend note (asserted k) Links.History.empty live
  have right := register (Links.grow _ live)
    (atEnd .zero (asserted k) (Theory.Compile.base k) single single note)
  exact .impIntro (.conjIntro (.impElim (PRA.under _ (startProof _ _ _ _ _ _ _ _)) assumeEq)
    (PRA.under _ (.conjIntro hist right)))

def rootInPRA (k : Nat) (rest : Program 3) :
    Proof (n := 0) [] (.all (rootLaw k rest (.var 0))) :=
  .allIntro (rootLawProof _ _ _)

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
