import TimeTravelZF.BoundaryTablePagePairs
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

open Travel (size)
namespace Pages
variable {src₀ dst₀ : Row n}

def valid (k : Nat) (N p b log : Term n) :=
  Support.Check.valid N (snapshot k p b) log

def move (B : Term n) (eq : Proof Δ (.eq S p)) (old : Proof Δ (valid k N p b log)) :
    Proof Δ (valid k N S B log) := by
  have pages : Proof Δ (.eq (fst (snapshot k S B)) (fst (snapshot k p b))) :=
    (pairFields.left _ _).eqTrans ((mapTwo (Lists.transform (pageReader k)) eq (.refl .zero)).eqTrans
      (pairFields.left _ _).symmEq)
  exact (mapTwo (Inputs.check (Entries.step Support.Check.inspect)) (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) pages))).eqTrans old

def append (B : Term n) (old : Proof Δ (valid k N p b log)) :
    Proof Δ (valid k N (savedPage p b) B log) :=
  Support.Check.advance old (fun hit => Preserve.oldPage B hit)

def triple (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x)))
    (old : Proof Δ (valid k cfg.budget src₀.log src₀.board log)) :
    Proof Δ (valid k cfg.budget dst₀.log dst₀.board log) := by
  let b := debit src₀.board
  let N := cfg.budget
  let p := src₀.log
  let a := level k b x
  have before := move b (.refl p) old
  have first := append (History.Insertion.base k N p b x) before
  have second := append (History.Insertion.firstRoof k N p b x a) first
  exact move _ (.conjLeft step) (append dst₀.board second)

def pairStep (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (valid k N (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board log)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (valid k N dst.log dst.board log) := by
  let src := Batch.Mixed.now k policy g i
  let b := debit src.board
  let u := Series.body k (header g).budget src.log b .zero 1
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have first := append u (move b (.refl src.log) old)
  exact move _ eq (append u first)

def returnStep (step : Proof Δ (Batch.Mixed.returned k policy g i p b))
    (old : Proof Δ (valid k N (Batch.Mixed.now k policy g i).log (Batch.Mixed.now k policy g i).board log)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (valid k N dst.log dst.board log) :=
  move _ (.conjLeft (.conjRight (.conjRight step))) old

def register (pc f : Term n)
    (old : Proof Δ (valid k N src₀.log src₀.board log))
    (ok : Proof Δ (Support.Check.condition N (fst (snapshot k src₀.log src₀.board))
      (page k N src₀) .zero w)) :
    Proof Δ (valid k N src₀.log src₀.board (nextLog k N log f src₀.log (debit src₀.board) pc w)) := by
  let p := src₀.log
  let b := debit src₀.board
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let a := roof (time k N p b .zero 0) N (indices x)
  let d := roof (time k N p b .zero 1) N (indices z)
  let u := page k N src₀
  have e := Mixed.freshTarget (Δ := Δ) log f x z x a d u a pc w
  exact Entries.append old ((mapTwo Support.Check.inspect e (.refl _)).eqTrans
    (Support.Check.encode _ _ _ _ _ _ _ _ _ ok))
end Pages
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
