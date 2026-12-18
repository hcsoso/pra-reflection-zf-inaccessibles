import TimeTravelZF.BoundaryTablePageLog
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
namespace Pages
variable {src₀ : Row n}

def update (k : Nat) (policy : Program 3) (g i log pc w c : Term n) (src : Row n) :=
  let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
  let log₂ := finalLog k policy g i log pc w c src
  Formula.imp (valid k (header g).budget src.log src.board log)
    (valid k (header g).budget dst.log dst.board log₂)

def advance (log pc w c : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src₀ x)))
    (post : Proof Δ (Batch.Mixed.post k policy g i p b))
    (fuel : Proof Δ (Internal.lower (Frame.fuel src₀.board) (.numeral 3))) :
    Proof Δ (update k policy g i log pc w c src₀) := by
  let P := valid k (header g).budget src₀.log src₀.board log
  have old : Proof (P :: Δ) P := assumeEq
  have birth := PRA.under P step
  have left := PRA.under P (Proof.conjLeft post)
  have right := PRA.under P (Proof.conjLeft (Proof.conjRight post))
  have back := PRA.under P (Proof.conjRight (Proof.conjRight post))
  have pos := Frame.debitWidth (Δ := P :: Δ) k src₀.board
  have mem₁ := fromDraw birth (PRA.under P fuel)
  have mem₂ := keep left mem₁
  have hit₁ := Support.Check.left (demand mem₁ w c 3 pos) (Support.Check.savedTag _ _ _ _ _)
  have hit₂ := Support.Check.right (demand mem₂ w c 4 pos) (Support.Check.savedTag _ _ _ _ _)
  have first := register (src₀ := Batch.Mixed.now k policy g (.unary .succ i)) pc (leftHole c)
    (triple birth old) hit₁
  have second := register (src₀ := Batch.Mixed.now k policy g (Ordinary.bump 2 i)) pc (rightHole c)
    (pairStep left first) hit₂
  exact .impIntro (returnStep back (pairStep right second))

def priced (entry : Proof Δ (Ordinary.entry b h)) :
    Proof Δ (Internal.lower (Frame.fuel b) (.numeral 3)) :=
  extendBound (.conjRight entry) (Ordinary.liftBy 3
    (fitOfGap (zeroAdd (Ordinary.bump 2 (Ordinary.twice (Ordinary.twice h))))))

def law (k : Nat) (policy driver : Program 3) (a i x p b log pc w c : Term n) :=
  let g := SourceBudget.input k a
  Formula.imp (Batch.Mixed.inputsAt k policy g i x p b)
    (.imp (Batch.Mixed.commandsAt k policy driver g i x p b)
      (update k policy g i log pc w c (Batch.Mixed.now k policy g i)))

def lawProof (k : Nat) (policy driver : Program 3) (a i x p b log pc w c : Term n) :
    Proof Δ (law k policy driver a i x p b log pc w c) := by
  let g := SourceBudget.input k a
  let args := Batch.Mixed.inputsAt k policy g i x p b
  let cmd := Batch.Mixed.commandsAt k policy driver g i x p b
  have old : Proof (cmd :: args :: Δ) args := .logical (.premise (.succ .zero))
  have req : Proof (cmd :: args :: Δ) cmd := .logical (.premise .zero)
  have run := Batch.Mixed.repeatAt old req (Batch.Mixed.sourceFloor k a)
  have step := Batch.Mixed.insertStep (.conjLeft old) (.conjLeft req) (.conjLeft (.conjRight old))
  have last := Proof.conjRight run
  have post : Proof (cmd :: args :: Δ) (Batch.Mixed.post k policy g i p b) :=
    .conjIntro (.conjLeft run) (.conjIntro (.conjLeft last) (.conjLeft (.conjRight last)))
  exact .impIntro (.impIntro (advance log pc w c (.conjRight step) post
    (.conjLeft (.conjRight (.conjRight old)))))

def pagesInPRA (k : Nat) (policy driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k policy driver
      (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))) := by
  repeat apply Proof.allIntro
  exact lawProof k policy driver _ _ _ _ _ _ _ _ _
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
