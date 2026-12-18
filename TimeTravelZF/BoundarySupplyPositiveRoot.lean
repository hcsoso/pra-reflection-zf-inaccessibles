import TimeTravelZF.BoundarySupplyPositiveOpen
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

def seed (k : Nat) (rest : Program 3) (p body pc l : Term n) :=
  let deps := singleton k body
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
  let log := Term.zero (n := n)
  let ctx := Theory.Compile.base k (n := n)
  let ann := single (n := n)
  let kids := single (n := n)
  let ref := reference log (asserted k) ctx ann kids
  let ledger := Travel.snoc .zero (Ledger.entry (Annotation.page note) ctx (Annotation.deps note) ann)
  let value := Travel.denial row.key row.marker (dest (SourceBudget.leftTree k p) .zero Reindex.emptyFrame) deps
  let pool := Travel.snoc .zero (datum .zero (asserted k) (Travel.denial row.key row.marker (dest (SourceBudget.leftTree k p) .zero Reindex.emptyFrame) deps)
    note ref Reindex.emptyFrame (Env.obj Reindex.emptyFrame) (page (k+1) cfg) cfg.height
    (stampAt (k+1) cfg 2) (stampAt (k+1) cfg 3) row.amount row.first row.second)
  let table := sourceTable (k+1) p
  let log₁ := OrdinaryCall.append log note ref
  Formula.conj (state (k+1) (SourceBudget.leading rest) ledger (Travel.snoc .zero single)
    g .one table log₁ .zero (asserted k) value note ref Reindex.emptyFrame (Env.obj Reindex.emptyFrame)
    (page (k+1) cfg) cfg.height (stampAt (k+1) cfg 2) (stampAt (k+1) cfg 3)
    row.amount row.first row.second)
    (.conj (opened k body value Reindex.emptyFrame pc l)
    (.conj (live (k+1) (SourceBudget.leading rest) g .one table log₁ (required (asserted k)) pool)
    (Stage.ready (k+1) (SourceBudget.leading rest) ledger (Travel.snoc .zero single)
      g .one table log₁ (Travel.snoc .zero (datum (size log₁) (asserted k) (Travel.denial row.key row.marker (dest (SourceBudget.leftTree k p) .zero Reindex.emptyFrame) deps)
    note ref Reindex.emptyFrame (Env.obj Reindex.emptyFrame) (page (k+1) cfg) cfg.height
    (stampAt (k+1) cfg 2) (stampAt (k+1) cfg 3) row.amount row.first row.second))
      (bookContext k) (TreeScan.push value deps) (TreeScan.push note ann) (TreeScan.push ref kids)
      (TreeScan.push (size .zero) single))))


def init (rest : Program 3) (body pc l : Term n)
    (ok : Proof Δ (.eq (.unary (Theory.refute (k+1)) p) .one)) :
    Proof Δ (seed k rest p body pc l) := by
  let ctx := Theory.Compile.base k (n := n)
  let deps := singleton k body
  let g := SourceBudget.input (k+1) p
  let cfg := header g
  let row := here (k+1) (SourceBudget.leading rest) g .one
  let j := pivotAt (k+1) cfg
  let v := roof (stampAt (k+1) cfg 2) row.amount row.first
  let z := roof (stampAt (k+1) cfg 3) row.amount row.second
  let pivot := roof (stampAt (k+1) cfg 2) cfg.budget (indices j)
  let note := Annotation.encode row.key row.marker j v z (Prefix.Check.body (k+1) (page (k+1) cfg))
    pivot .zero (SourceBudget.leftTree k p) Reindex.emptyFrame deps
  have boot := Proof.impElim (startProof k rest p .zero deps ctx single single) ok
  have hist := Scope.extend note (asserted k) Links.History.empty (baseLinks (Δ := Δ) k)
  have tail₀ := Coverage.positive (witness k body) .zero .zero .zero (existential (Δ := Δ) k)
    (Coverage.empty .zero (size .zero))
  have cover := sealContext (T := note) (log := .zero) (asserted k)
    (payloadEq _ _ _ _ _ _ _ _ _ _ _) tail₀
  have dir₁ := Directory.store (Directory.initial _) cover
  have call := Proof.conjIntro hist (.conjIntro dir₁ boot)
  have start := Stage.beginList call
  have tail := Stage.nonDenial (witness k body) .zero .zero start (existential k)
  have pool := pushCall (Mobile.empty _ _ _ _ _ _ _) call (withinSelf _)
  exact .conjIntro call (.conjIntro (openBook _ _ _ _ _ _)
    (.conjIntro pool (gather tail pool (Travel.Birth.last _ _))))

def seedInPRA (k : Nat) (rest : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all
      (.imp (.eq (.unary (Theory.refute (k+1)) (.var 3)) .one)
        (seed k rest (.var 3) (.var 2) (.var 1) (.var 0))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (init rest _ _ _ assumeEq)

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
