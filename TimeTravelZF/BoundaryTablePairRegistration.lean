import TimeTravelZF.BoundaryTableSpecialPair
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

variable {src₀ dst₀ : Row n}

def nextLog (k : Nat) (N log f p b pc w : Term n) :=
  append log (specialNote k N p b pc w) (specialRef log f)

def shiftedAt (k : Nat) (N : Term n) (dst : Row n)
    (v q table log f p b pc w : Term n) :=
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  copied k N dst v q table (nextLog k N log f p b pc w) f
    (specialNote k N p b pc w) (specialRef log f) w (Env.obj w)
    (Series.body k N p b .zero 1) .zero (time k N p b .zero 0) (time k N p b .zero 1)
    N (indices x) (indices z)

def grow (a : Term n) (old : Proof Δ (registered k N src₀ table log f x t r w m u l A B c C D)) :
    Proof Δ (registered k N src₀ table (Travel.snoc log a) f x t r w m u l A B c C D) := by
  have recd := Proof.conjLeft old
  exact .conjIntro (.conjIntro (.conjLeft recd)
    (.conjIntro (Mixed.laterHit a (.conjLeft (.conjRight recd))) (.conjRight (.conjRight recd))))
    (.conjRight old)

def pairDiag (step : Proof Δ (Batch.Mixed.pairResult k policy g i)) :
    let row := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (Color.Checked.diagonal (snapshot k row.log row.board)) := by
  let now := Batch.Mixed.now k policy g i
  let N := (header g).budget
  let b := debit now.board
  let u := Series.body k N now.log b .zero 1
  let p := Series.logAt k N now.log b .zero 1
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  exact afterDiagonal (k := k) (N := N) (p := p) (b := u) (c := .one) (i := .zero) (f := .one)
    (e := .binary (Machine.upperEdges k) u .zero) _ eq

def launchPair (table log pc : Term n)
    (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (early : Proof Δ (Env.live (Series.handle k (header g).budget (Batch.Mixed.now k policy g i).log
      (debit (Batch.Mixed.now k policy g i).board) .zero 0) (Env.obj w)))
    (funds : Proof Δ (Internal.lower (header g).budget (required f))) :
    let src := Batch.Mixed.now k policy g i
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (issuedAt k (header g).budget dst table log f src.log (debit src.board) pc w) :=
  issue (dst₀ := Batch.Mixed.now k policy g (.unary .succ i)) table log pc
    (Batch.Mixed.newPair step) (pairDiag step) early funds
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
