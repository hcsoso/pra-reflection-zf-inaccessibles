import TimeTravelZF.BoundarySupplyStageFreeze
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

def ready (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots : Term n) :=
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) i g)
    (.conj (current k (compile k driver) g i)
    (.conj (Links.History.consistent ledger log)
    (.conj (invariant book dir log)
    (.conj (staged k driver g i table log book)
    (.conj (availableNow log ctx ann kids)
      (covers book (size log) ctx deps ann kids slots))))))

def beginList (old : Proof Δ (state k driver ledger dir g i table log book f x t r w m u l A B c C D)) :
    Proof Δ (ready k driver ledger dir g i table log book .zero .zero .zero .zero .zero) := by
  have rows := Proof.conjRight old
  have run := Proof.conjRight rows
  have now := Proof.conjRight run
  exact .conjIntro (.conjLeft run) (.conjIntro (.conjLeft now)
    (.conjIntro (.conjLeft old) (.conjIntro (.conjLeft rows)
      (.conjIntro (prepare (.conjLeft (.conjRight now)))
        (.conjIntro (Inputs.initial _ _) (Coverage.empty _ _))))))

def collect (all : Proof Δ (ready k driver ledger dir g i table log book ctx deps ann kids slots))
    (clock : Proof Δ (.eq B (.unary .succ A)))
    (live : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D)) :
    Proof Δ (ready k driver ledger dir g i table log
      (Travel.snoc book (datum (size log) f x t r w m u l A B c C D))
      (TreeScan.push (neg f) ctx) (TreeScan.push x deps) (TreeScan.push t ann)
      (TreeScan.push r kids) (TreeScan.push (size book) slots)) := by
  have now := Proof.conjRight all
  have hist := Proof.conjRight now
  have rows := Proof.conjRight hist
  have list := Proof.conjRight rows
  have context := Proof.conjRight list
  have hit := Proof.conjLeft (.conjRight (.conjLeft live))
  exact .conjIntro (.conjLeft all) (.conjIntro (.conjLeft now)
    (.conjIntro (.conjLeft hist) (.conjIntro (Directory.grow _ (.conjLeft rows))
      (.conjIntro (add (.conjLeft list) clock live)
        (.conjIntro (Scope.register (.conjLeft context) hit)
          (Coverage.add _ _ _ _ _ _ _ _ _ _ _ _ _ (.conjRight context)))))))

def beginListLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book f x t r w m u l A B c C D : Term n) :=
  Formula.imp (state k driver ledger dir g i table log book f x t r w m u l A B c C D)
      (ready k driver ledger dir g i table log book .zero .zero .zero .zero .zero)

def beginListLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book f x t r w m u l A B c C D : Term n) :
    Proof Δ (beginListLaw k driver ledger dir g i table log book f x t r w m u l A B c C D) := by
  unfold beginListLaw
  repeat apply Proof.impIntro
  exact beginList (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (f := f) (x := x) (t := t) (r := r) (w := w) (m := m) (u := u) (l := l) (A := A) (B := B) (c := c) (C := C) (D := D)
    (.logical (.premise .zero))

def beginListInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (beginListLaw k driver
      (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10)
      (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact beginListLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


def collectLaw (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots f x t r w m u l A B c C D : Term n) :=
  Formula.imp (ready k driver ledger dir g i table log book ctx deps ann kids slots)
    (.imp (.eq B (.unary .succ A))
    (.imp (armed k driver g i table log f x t r w m u l A B c C D)
      (ready k driver ledger dir g i table log
      (Travel.snoc book (datum (size log) f x t r w m u l A B c C D))
      (TreeScan.push (neg f) ctx) (TreeScan.push x deps) (TreeScan.push t ann)
      (TreeScan.push r kids) (TreeScan.push (size book) slots))))

def collectLawProof (k : Nat) (driver : Program 3) (ledger dir g i table log book ctx deps ann kids slots f x t r w m u l A B c C D : Term n) :
    Proof Δ (collectLaw k driver ledger dir g i table log book ctx deps ann kids slots f x t r w m u l A B c C D) := by
  unfold collectLaw
  repeat apply Proof.impIntro
  exact collect (ledger := ledger) (dir := dir) (g := g) (i := i) (table := table) (log := log) (book := book) (ctx := ctx) (deps := deps) (ann := ann) (kids := kids) (slots := slots) (f := f) (x := x) (t := t) (r := r) (w := w) (m := m) (u := u) (l := l) (A := A) (B := B) (c := c) (C := C) (D := D)
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def collectInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (collectLaw k driver
      (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12)
      (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact collectLawProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _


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
