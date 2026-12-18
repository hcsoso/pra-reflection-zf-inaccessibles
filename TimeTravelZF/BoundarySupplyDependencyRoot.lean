import TimeTravelZF.BoundarySupplyAttach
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

open Theory.Compile

def start (k : Nat) (rest : Program 3) (p log deps ctx ann kids : Term n) :=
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
  let ref := reference log (asserted k) ctx ann kids
  running (k+1) (SourceBudget.leading rest) g .one (sourceTable (k+1) p)
    (append log note ref) .zero (asserted k)
    (Travel.denial row.key row.marker (dest (SourceBudget.leftTree k p) .zero Reindex.emptyFrame) deps)
    note ref Reindex.emptyFrame (Env.obj Reindex.emptyFrame) (page (k+1) cfg) cfg.height
    (stampAt (k+1) cfg 2) (stampAt (k+1) cfg 3) row.amount row.first row.second

def startProof (k : Nat) (rest : Program 3) (p log deps ctx ann kids : Term n) :
    Proof Δ (.imp (.eq (.unary (Theory.refute (k+1)) p) .one)
      (start k rest p log deps ctx ann kids)) := by
  apply Proof.impIntro
  have ok : Proof (.eq (.unary (Theory.refute (k+1)) p) .one :: Δ)
      (.eq (.unary (Theory.refute (k+1)) p) .one) := assumeEq
  have now := Proof.conjLeft (.conjRight (SourceBudget.step
    (Δ := .eq (.unary (Theory.refute (k+1)) p) .one :: Δ) (k+1) rest p))
  have link := Opening.reserve now
  have split := SourceBudget.splitProof rest (refutationValid _ ok)
  have funds := Proof.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight split))))
  exact .conjIntro (SourceBudget.firstCheck _ _ _) (.conjIntro now
    (.conjIntro (empty _ _ _ _ _) (.conjIntro (nextTime _ _ _ _ _ 2)
      (.conjIntro (OrdinaryCall.launch rest log deps ctx ann kids ok)
        (.conjIntro (encodedRegistration _ _ _ _ _ _ _ _ link) (.conjLeft (.conjLeft funds)))))))

def startInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (Formula.imp (.eq (.unary (Theory.refute (k+1)) (.var 5)) .one) (start k driver
      (.var 5) (.var 4) (.var 3)
      (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  exact startProof _ _ _ _ _ _ _ _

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
