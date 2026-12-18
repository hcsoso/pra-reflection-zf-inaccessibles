import TimeTravelZF.BoundaryTableOriginLog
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
open Support.Check.Origin (leftHole rightHole)
variable {labels : Term n}

def safeLog (N labels log : Term n) :=
  Formula.conj (Support.Check.Origin.valid N labels log) (Mixed.sites Support.Check.Scope.gate log)

def appendShape (k : Nat) (N p b pc f : Term n)
    (old : Proof Δ (Mixed.sites Support.Check.Scope.gate log))
    (ok : Proof Δ (Support.Check.Scope.shape w))
    (nz : Proof Δ (nonzeroTerm (fst w))) :
    Proof Δ (Mixed.sites Support.Check.Scope.gate (nextLog k N log f p b pc w)) := by
  let x := Series.handle k N p b .zero 0
  let z := Series.handle k N p b .zero 1
  let a := roof (time k N p b .zero 0) N (indices x)
  let d := roof (time k N p b .zero 1) N (indices z)
  let u := Prefix.Check.body k (Series.body k N p b .zero 1)
  have e := Mixed.freshTarget (Δ := Δ) log f x z x a d u a pc w
  rw [← Support.Check.Scope.substTest] at ok
  have gate := (Support.Check.Scope.equation (Δ := Δ) (size log) f x a pc .zero w u
    .zero .zero .zero .zero).eqTrans ((Inputs.Test.correct _ Support.Check.Scope.basic).give ok)
  have test := Mixed.acceptSpecial (gate := Support.Check.Scope.gate) (.conjIntro nz gate)
  exact Entries.append old ((mapTwo (Mixed.inspect Support.Check.Scope.gate) e (.refl _)).eqTrans test)

def sitesAfter (k : Nat) (policy : Program 3) (g i pc : Term n) (src : Row n)
    (old : Proof Δ (Mixed.sites Support.Check.Scope.gate log))
    (ok : Proof Δ (Support.Check.Scope.oneArg (width k src.board) (Env.obj w) c)) :
    Proof Δ (Mixed.sites Support.Check.Scope.gate (finalLog k policy g i log pc w c src)) := by
  let first := Batch.Mixed.now k policy g (.unary .succ i)
  let second := Batch.Mixed.now k policy g (Ordinary.bump 2 i)
  let h := size src.log
  let N := (header g).budget
  have left := appendShape k N first.log (debit first.board) pc (leftHole c) old
    (Support.Check.Scope.build w h 3 (Support.Check.Scope.leftForm ok))
    (savedLive _ _ _ (nodeLive _ _))
  exact appendShape k N second.log (debit second.board) pc (rightHole c) left
    (Support.Check.Scope.build w h 4 (Support.Check.Scope.rightForm ok))
    (savedLive _ _ _ (nodeLive _ _))

def safeAfter (k : Nat) (policy : Program 3) (g i pc : Term n) (src : Row n)
    (old : Proof Δ (safeLog (header g).budget labels log))
    (ok : Proof Δ (Support.Check.Scope.oneArg (width k src.board) (Env.obj w) c))
    (facts : Proof Δ (checks (header g).budget labels w (width k src.board) c (size src.log))) :
    Proof Δ (safeLog (header g).budget (labelsAfter labels w c)
      (finalLog k policy g i log pc w c src)) :=
  .conjIntro (validAfter k policy g i pc src (.conjLeft old) facts)
    (sitesAfter k policy g i pc src (.conjRight old) ok)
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
