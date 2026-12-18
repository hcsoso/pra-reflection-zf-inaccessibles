import TimeTravelZF.BoundaryTablePhysicalChild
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

namespace PhysicalBook
open Saved
open Saved.Dependencies (datum context fields terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage (indexOf)
variable {ledger dir vault shelf : Term n}

def law (k : Nat) (policy driver : Program 3) (a i x p b table log pc w c ledger book dir vault shelf f t r h : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g i
  Formula.imp (Batch.Mixed.inputsAt k policy g i x p b)
    (.imp (Batch.Mixed.commandsAt k policy driver g i x p b)
    (.imp (state k (header g).budget src.log table log ledger book dir vault shelf)
      (continued k policy g i table log pc w c ledger book dir vault shelf f t r h src)))

def lawProof (k : Nat) (policy driver : Program 3) (a i x p b table log pc w c ledger book dir vault shelf f t r h : Term n) :
    Proof Δ (law k policy driver a i x p b table log pc w c ledger book dir vault shelf f t r h) := by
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
  exact .impIntro (.impIntro (.impIntro (continueAt pc w c f t r h
    (PRA.under _ (Proof.conjRight step)) (PRA.under _ post) (.logical (.premise .zero)))))

def physicalInPRA (k : Nat) (policy driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k policy driver
      (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact lawProof k policy driver _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end PhysicalBook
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
