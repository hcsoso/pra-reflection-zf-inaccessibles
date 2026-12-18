import TimeTravelZF.BoundarySupplyMobileGather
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

open Theory.Compile Aux.Boundary

def pushCallLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book bound pool f x t r w m u l A B c C D : Term n) :=
  Formula.imp (live k driver g i table log bound pool)
    (.imp (Directory.state k driver ledger dir g i table log book f x t r w m u l A B c C D)
    (.imp (Internal.lower bound (required f))
      (live k driver g i table log bound (Travel.snoc pool (datum .zero f x t r w m u l A B c C D)))))

def pushCallLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book bound pool f x t r w m u l A B c C D : Term n) :
    Proof Δ (pushCallLaw k driver ledger dir g i table log book bound pool f x t r w m u l A B c C D) := by
  unfold pushCallLaw
  repeat apply Proof.impIntro
  exact pushCall (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (bound := bound) (pool := pool) (f := f) (x := x) (t := t) (r := r) (w := w) (m := m) (u := u) (l := l) (A := A) (B := B) (c := c) (C := C) (D := D)
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def pushCallInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (pushCallLaw k driver
      (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11)
      (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact pushCallLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


def existential (k : Nat) :
    Proof Δ (Formula.eq (hd (ClosedUse.form (hypothesis k))) (.numeral 8)).neg := by
  apply Proof.impIntro
  let formula : Term n := ClosedUse.form (hypothesis k)
  have raw : Proof Δ (.eq formula (tagTerm 10 (ClosedUse.form (tower (localCollect 0) k)))) :=
    fixedEq 10 (p := Source.Quote.form (tower (localCollect 0) k))
      (xs := Fin.cases .zero (Fin.cases .zero Fin.elim0)) (.refl _)
  have tag := (Ledger.headEqOf raw).eqTrans (headEq _ _)
  exact .impElim (Travel.Anchor.distinct 10 8 (by decide))
    ((PRA.under _ tag).symmEq.eqTrans assumeEq)

def initialContext (k : Nat) (rest : Program 3) (p : Term n) :=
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
  Formula.conj (live (k+1) (SourceBudget.leading rest) g .one table log₁ (required (asserted k)) pool)
    (Stage.ready (k+1) (SourceBudget.leading rest) ledger (Travel.snoc .zero single)
      g .one table log₁ (Travel.snoc .zero (datum (size log₁) (asserted k) (Travel.denial row.key row.marker (dest (SourceBudget.leftTree k p) .zero Reindex.emptyFrame) deps)
    note ref Reindex.emptyFrame (Env.obj Reindex.emptyFrame) (page (k+1) cfg) cfg.height
    (stampAt (k+1) cfg 2) (stampAt (k+1) cfg 3) row.amount row.first row.second))
      (bookContext k) (TreeScan.push value deps) (TreeScan.push note ann) (TreeScan.push ref kids)
      (TreeScan.push (size .zero) single))

def prepareRoot (rest : Program 3) (ok : Proof Δ (.eq (.unary (Theory.refute (k+1)) p) .one)) :
    Proof Δ (initialContext k rest p) := by
  have call := Directory.init rest ok
  have start := Stage.beginList call
  have tail := Stage.nonDenial .zero .zero .zero start (existential k)
  have pool := pushCall (empty _ _ _ _ _ _ _) call (withinSelf _)
  exact .conjIntro pool (gather tail pool (Travel.Birth.last _ _))

def rootInPRA (k : Nat) (rest : Program 3) :
    Proof (n := 0) [] (.all (.imp (.eq (.unary (Theory.refute (k+1)) (.var 0)) .one)
      (initialContext k rest (.var 0)))) :=
  .allIntro (.impIntro (prepareRoot rest assumeEq))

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
