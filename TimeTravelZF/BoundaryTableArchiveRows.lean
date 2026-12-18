import TimeTravelZF.BoundaryTablePageLaw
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

namespace ArchiveRows
open Travel (size snoc)
open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage
open Cert.Vault
variable {ledger book dir vault shelf slots zs : Term n}

def valid (log ledger book dir vault shelf : Term n) :=
  Formula.conj (Links.History.consistent ledger log)
    (.conj (Directory.invariant book dir log)
      (.conj (Frozen.saved log) (Frozen.Shadow.Storage.valid log vault shelf)))

def empty (book : Term n) : Proof Δ (valid .zero .zero book .zero .zero .zero) :=
  .conjIntro Links.History.empty (.conjIntro (Directory.initial book)
    (.conjIntro (Entries.nil _ _) Frozen.Shadow.Storage.empty))

def addCertificate (y : Term n) (old : Proof Δ (valid log ledger book dir vault shelf)) :
    Proof Δ (valid log ledger (snoc book y) dir vault shelf) :=
  .conjIntro (.conjLeft old) (.conjIntro (Directory.grow y (.conjLeft (.conjRight old)))
    (.conjRight (.conjRight old)))

def addDirectory (f j v pc l w u : Term n)
    (old : Proof Δ (Directory.invariant book dir log))
    (all : Proof Δ (covers book (size log) ctx xs ann kids slots)) :
    Proof Δ (Directory.invariant book (snoc dir slots)
      (snoc log (Mixed.item (size log) f j v pc l w u ctx xs ann kids))) := by
  have len := Proof.conjLeft old
  have hit := (mapTwo Lists.lookup (.refl (snoc dir slots)) len).eqTrans (Travel.Birth.last dir slots)
  exact .conjIntro ((Travel.Birth.length _ _).eqTrans
    ((mapOne .succ len).eqTrans (Travel.Birth.length _ _).symmEq))
    (Entries.append (Entries.move (.conjRight old) (fun h => Directory.keep slots h))
      (Directory.encode _ _ (Directory.saveAt hit all)))

def save (f j v pc l u : Term n)
    (old : Proof Δ (valid log ledger book dir vault shelf))
    (links : Proof Δ (availableNow log ctx ann kids))
    (all : Proof Δ (covers book (size log) ctx xs ann kids slots))
    (nums : Proof Δ (Frozen.live w ctx ann kids))
    (marks : Proof Δ (Frozen.Shadow.covers w ctx deps zs)) :
    Proof Δ (valid (snoc log (Mixed.item (size log) f j v pc l w u ctx xs ann kids))
      (snoc ledger (Ledger.entry u ctx xs ann)) book (snoc dir slots)
      (snoc vault deps) (snoc shelf zs)) := by
  have data := Proof.conjRight (Proof.conjRight old)
  exact .conjIntro (Links.History.store _ _ _ _ (.conjLeft old) links)
    (.conjIntro (addDirectory _ _ _ _ _ _ _ (.conjLeft (.conjRight old)) all)
      (.conjIntro (Entries.append (.conjLeft data) (Mixed.saveNumerical _ _ _ _ _ _ _ _ nums))
        (Mixed.saveLabels _ _ _ _ _ _ _ _ _ (.conjRight data) marks)))

def changeLog (e : Proof Δ (.eq s log)) (old : Proof Δ (valid log ledger book dir vault shelf)) :
    Proof Δ (valid s ledger book dir vault shelf) := by
  have len := mapOne Lists.size e
  have move {q : Program 2} {z : Term n} (h : Proof Δ (Entries.allAt q log z)) :
      Proof Δ (Entries.allAt q s z) :=
    (mapTwo (Inputs.check (Entries.step q)) len (mapTwo .pairCode e (.refl z))).eqTrans h
  have index := Proof.conjLeft (Proof.conjRight old)
  have data := Proof.conjRight (Proof.conjRight old)
  have marks := Proof.conjRight data
  exact .conjIntro (Saved.Dependencies.Scope.transport e (.conjLeft old))
    (.conjIntro (.conjIntro (len.eqTrans (.conjLeft index)) (move (.conjRight index)))
      (.conjIntro (move (.conjLeft data)) (.conjIntro (len.eqTrans (.conjLeft marks))
        (.conjIntro (len.eqTrans (.conjLeft (.conjRight marks))) (move (.conjRight (.conjRight marks)))))))

end ArchiveRows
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
