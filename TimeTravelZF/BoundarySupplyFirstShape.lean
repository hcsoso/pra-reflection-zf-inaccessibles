import TimeTravelZF.BoundarySupplyPositiveBody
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

namespace FirstCut

theorem unchanged (A : Aux.F) (σ : Nat → Nat) (fixes : ∀ i, i < A.obj → σ i = i) :
    A.rename σ = A := by
  induction A generalizing σ <;> simp only [Aux.F.obj] at fixes <;> simp only [Aux.F.rename]
  case ex B ih =>
    congr 1
    apply ih
    intro j hj
    cases j with
    | zero => rfl
    | succ i =>
      change Nat.succ (σ i) = Nat.succ i
      rw [fixes i (by omega)]
  all_goals first
    | rfl
    | (congr 1 <;> first | apply fixes _ (by omega) | solve_by_elim [*] | (apply_assumption <;> intro i hi <;> apply fixes <;> omega))

theorem liftClosed {A : Aux.F} (ok : A.Fits 0 0) : A.lift = A :=
  unchanged A Nat.succ (fun _ h => by have := ok.1; omega)

theorem pagesFixed (k : Nat) :
    (Theory.Compile.pages k).map Aux.F.lift = Theory.Compile.pages k := by
  have a := liftClosed (A := (assumption k).neg) (assumptionFits k)
  have b := liftClosed (hypothesisFits k)
  simp only [Theory.Compile.pages,List.map_cons,List.map_nil,a,b]

def data (k : Nat) : Aux.F × Aux.Tree × Aux.Tree :=
  match restTree k with
  | .cut A left right => (A,left,right)
  | t => (.roof 0,t,t)

theorem shape (k : Nat) :
    restTree k = .cut (data k).1 (data k).2.1 (data k).2.2 := rfl

def gamma (k : Nat) := tower (localCollect 0) k :: Theory.Compile.pages k
def formula (k : Nat) : Term n := ClosedUse.form (data k).1
def leftTree (k : Nat) : Term n :=
  val (Source.Quote.addr (data k).2.1 ((data k).1 :: gamma k))
def rightTree (k : Nat) : Term n :=
  val (Source.Quote.addr (data k).2.2 ((data k).1.neg :: gamma k))
def context (k : Nat) : Term n := TreeScan.push (matrix k) (bookContext k)
def cell (k : Nat) : Term n := cutCell (formula k) (context k) (leftTree k) (rightTree k)

def instruction (k : Nat) : Proof Δ (.eq (code (below k)) (cell k)) := by
  unfold below
  rw [pagesFixed, shape]
  have ctx := Library.Encode.cons (Library.Encode.tag 8
    (Library.Encode.ident (Δ := Δ) (Source.Quote.form (assumption k))))
    (Library.Encode.cons (Library.Encode.ident (Source.Quote.form (hypothesis k))) Library.Encode.zero)
  exact Library.Encode.two (Library.Encode.ident (Source.Quote.form (data k).1))
    (Library.Encode.cons (Library.Encode.ident (Source.Quote.form (tower (localCollect 0) k))) ctx)
    (Library.Encode.ident (Source.Quote.addr (data k).2.1 ((data k).1 :: gamma k)))
    (Library.Encode.ident (Source.Quote.addr (data k).2.2 ((data k).1.neg :: gamma k)))

end FirstCut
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
