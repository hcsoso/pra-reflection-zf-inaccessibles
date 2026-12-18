import TimeTravelZF.BoundarySupplyPositiveDriver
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

def conjunction (A B : Aux.F) :
    Proof Δ (.eq (hd (ClosedUse.form (.conj A B))) (.numeral 9)) := by
  have h := Library.Encode.tag 9 (Library.Encode.join
    (Library.Encode.ident (Δ := Δ) (Source.Quote.form A))
    (Library.Encode.ident (Source.Quote.form B)))
  exact (Ledger.headEqOf h).eqTrans (headEq _ _)

def positiveMatrix (k : Nat) : Proof Δ (Formula.eq (hd (matrix k)) (.numeral 8)).neg := by
  have tag : Proof Δ (.eq (hd (matrix k)) (.numeral 9)) := by
    cases k with
    | zero => exact conjunction (.roof 0) (.conj Aux.Boundary.bankBelow (.conj (localRoofs 0) (localCollect 0)))
    | succ j =>
      exact conjunction (Aux.Boundary.node (localCollect 0))
        (.ex (.conj (.prec 0 1) (tower (localCollect 0) j)))
  exact .impIntro (.impElim (Travel.Anchor.distinct 9 8 (by decide))
    ((PRA.under _ tag).symmEq.eqTrans assumeEq))

def afterWitness (k : Nat) (rest : Program 3) (p body : Term n) :=
  let deps := singleton k body
  let g := SourceBudget.input (k+1) p
  let cfg := header g
  let row := here (k+1) (driverFor rest) g .one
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
  let next := Term.unary (n := n) .succ .one
  let data := TreeScan.push body (TreeScan.push value deps)
  let active := Travel.snoc .zero (datum (size log₁) (asserted k) value note ref Reindex.emptyFrame
    (Env.obj Reindex.emptyFrame) (page (k+1) cfg) cfg.height (stampAt (k+1) cfg 2)
    (stampAt (k+1) cfg 3) row.amount row.first row.second)
  Formula.conj (live (k+1) (driverFor rest) g next table log₁ (required (asserted k)) pool)
    (.conj (Stage.ready (k+1) (driverFor rest) ledger (Travel.snoc .zero single)
      g next table log₁ active (TreeScan.push (matrix k) (bookContext k)) data
      (TreeScan.push .zero (TreeScan.push note ann)) (TreeScan.push .zero (TreeScan.push ref kids))
      (TreeScan.push .zero (TreeScan.push (size .zero) single)))
    (.conj (Placement.part table (address k p) (code (below k)))
      (SourceBudget.funds cfg.budget (here (k+1) (driverFor rest) g next).board (code (below k)))))

def progress (rest : Program 3) (body : Term n)
    (ok : Proof Δ (.eq (.unary (Theory.refute (k+1)) p) .one)) :
    Proof Δ (afterWitness k rest p body) := by
  let g := SourceBudget.input (k+1) p
  have boot := init (second rest) body (address k p) (code (below k)) ok
  have run := Proof.conjLeft boot
  have now := Proof.conjLeft (.conjRight (.conjRight (.conjRight run)))
  have split := SourceBudget.splitProof (second rest) (refutationValid _ ok)
  have funds := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight split)))))
  have tick := atWitness (Δ := Δ) rest (regs (k+1) (driverFor rest) g .one) g
  have go := SourceBudget.pay now tick (.conjLeft funds)
  have smaller := SourceBudget.unaryBounds (u := tagTerm 6 (matrix k)) (g := bookContext k)
    (l := code (below k)) (opcode k) (.conjRight funds)
  have child := SourceBudget.liveChild funds smaller (.conjLeft (.conjRight (.conjRight go)))
  have next := advance run tick (.conjLeft funds)
  have pool := pushCall (Mobile.empty _ _ _ _ _ _ _) next (withinSelf _)
  have start := Stage.beginList next
  have base := Stage.nonDenial (witness k body) .zero .zero start (existential k)
  have context := gather base pool (Travel.Birth.last _ _)
  exact .conjIntro pool (.conjIntro (Stage.nonDenial body .zero .zero context (positiveMatrix k))
    (.conjIntro (placement k p) child))

def progressInPRA (k : Nat) (rest : Program 3) :
    Proof (n := 0) [] (.all (.all (.imp (.eq (.unary (Theory.refute (k+1)) (.var 1)) .one)
      (.conj (seed k (second rest) (.var 1) (.var 0) (address k (.var 1)) (code (below k)))
        (afterWitness k rest (.var 1) (.var 0)))))) :=
  .allIntro (.allIntro (.impIntro (.conjIntro (init _ _ _ _ assumeEq) (progress _ _ assumeEq))))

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
