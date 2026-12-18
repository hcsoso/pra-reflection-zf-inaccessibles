import TimeTravelZF.BoundarySupplyStageCut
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

def nonDenial (x t r : Term n) (all : Proof Δ (ready k driver ledger dir g i table log book ctx deps ann kids slots))
    (ne : Proof Δ (Formula.eq (hd f) (.numeral 8)).neg) :
    Proof Δ (ready k driver ledger dir g i table log book (TreeScan.push f ctx)
      (TreeScan.push x deps) (TreeScan.push t ann) (TreeScan.push r kids) (TreeScan.push .zero slots)) := by
  have skip : Proof Δ (Inputs.row Links.test (pair log (size log)) f t r) :=
    Links.encode (.impIntro (.absurd (.impElim (PRA.under _ ne) assumeEq)))
  have now := Proof.conjRight all
  have hist := Proof.conjRight now
  have rows := Proof.conjRight hist
  have list := Proof.conjRight rows
  have context := Proof.conjRight list
  exact .conjIntro (.conjLeft all) (.conjIntro (.conjLeft now)
    (.conjIntro (.conjLeft hist) (.conjIntro (.conjLeft rows)
      (.conjIntro (.conjLeft list)
        (.conjIntro (Inputs.extend (.conjLeft context) skip)
          (Coverage.positive x t r .zero ne (.conjRight context)))))))

def subset (all : Proof Δ (ready k driver ledger dir g i table log book ctx deps ann kids slots)) (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (ready k driver ledger dir g i table log book h
      (Reindex.subset ctx h deps) (Reindex.subset ctx h ann)
      (Reindex.subset ctx h kids) (Reindex.subset ctx h slots)) := by
  have now := Proof.conjRight all
  have hist := Proof.conjRight now
  have rows := Proof.conjRight hist
  have list := Proof.conjRight rows
  have context := Proof.conjRight list
  exact .conjIntro (.conjLeft all) (.conjIntro (.conjLeft now)
    (.conjIntro (.conjLeft hist) (.conjIntro (.conjLeft rows)
      (.conjIntro (.conjLeft list)
        (.conjIntro (Inputs.keep (.conjLeft context) sub)
          (Coverage.restrict (.conjRight context) sub))))))

def nonDenialLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots f x t r : Term n) :=
  Formula.imp (ready k driver ledger dir g i table log book ctx deps ann kids slots)
    (.imp (Formula.eq (hd f) (.numeral 8)).neg
      (ready k driver ledger dir g i table log book (TreeScan.push f ctx)
      (TreeScan.push x deps) (TreeScan.push t ann) (TreeScan.push r kids) (TreeScan.push .zero slots)))

def nonDenialLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots f x t r : Term n) :
    Proof Δ (nonDenialLaw k driver ledger dir g i table log book ctx deps ann kids slots f x t r) := by
  unfold nonDenialLaw
  repeat apply Proof.impIntro
  exact nonDenial (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (ctx := ctx) (deps := deps) (ann := ann) (kids := kids) (slots := slots) (f := f) (x := x) (t := t) (r := r)
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def nonDenialInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (nonDenialLaw k driver
      (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8)
      (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact nonDenialLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


def subsetLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots h : Term n) :=
  Formula.imp (ready k driver ledger dir g i table log book ctx deps ann kids slots)
    (.imp (Travel.sub h ctx)
      (ready k driver ledger dir g i table log book h
      (Reindex.subset ctx h deps) (Reindex.subset ctx h ann)
      (Reindex.subset ctx h kids) (Reindex.subset ctx h slots)))

def subsetLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots h : Term n) :
    Proof Δ (subsetLaw k driver ledger dir g i table log book ctx deps ann kids slots h) := by
  unfold subsetLaw
  repeat apply Proof.impIntro
  exact subset (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (ctx := ctx) (deps := deps) (ann := ann) (kids := kids) (slots := slots) (h := h)
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def subsetInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (subsetLaw k driver
      (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
      (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact subsetLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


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
