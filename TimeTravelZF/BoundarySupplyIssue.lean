import TimeTravelZF.BoundarySupplyHolds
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

open Theory.Compile

def initialCall (k : Nat) (rest : Program 3) (p log deps ctx ann kids : Term n) :=
  let g := SourceBudget.input (k+1) p
  let cfg := header g
  let row := here (k+1) (SourceBudget.leading rest) g .one
  let u := Prefix.Check.body (k+1) (page (k+1) cfg)
  let j := pivotAt (k+1) cfg
  let v := roof (stampAt (k+1) cfg 2) row.amount row.first
  let w := roof (stampAt (k+1) cfg 3) row.amount row.second
  let pivot := roof (stampAt (k+1) cfg 2) cfg.budget (indices j)
  issued cfg.budget (sourceTable (k+1) p) (snapshot (k+1) row.log row.board)
    log (asserted k) row.key row.marker j v w u pivot .zero (SourceBudget.leftTree k p)
    Reindex.emptyFrame deps ctx ann kids

/-- The reference identifies this particular ledger entry. Its children
must still be justified by the separate recursive context invariant. -/
def launch (rest : Program 3) (log deps ctx ann kids : Term n)
    (ok : Proof Δ (.eq (.unary (Theory.refute (k+1)) p) .one)) :
    Proof Δ (initialCall k rest p log deps ctx ann kids) := by
  have init := initialProof rest ok
  exact issue _ _ _ _ _ _ (.conjIntro (.conjLeft init) (.conjLeft (.conjRight init)))
    (noObjects _ _ _ _)

def launchInPRA (k : Nat) (rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all
      (.imp (.eq (.unary (Theory.refute (k+1)) (.var 5)) .one)
      (initialCall k rest (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (launch rest _ _ _ _ _ assumeEq)

def issuePair {offset : Nat} (log w deps ctx ann kids : Term n)
    (fresh : Proof Δ (ChoiceBatch.fresh k N p b i S t offset))
    (storedAt : Proof Δ (stored k N table pc f l r p b i S t offset))
    (diag : Proof Δ (Color.Checked.diagonal (snapshot k S t)))
    (early : Proof Δ (Env.live (Series.handle k N p b i offset) (Env.obj w))) :
    let x := Series.handle k N p b i offset
    let z := Series.handle k N p b i (offset+1)
    let u := Prefix.Check.body k (Series.body k N p b i (offset+1))
    let v := roof (time k N p b i offset) N (indices x)
    let mark := roof (time k N p b i (offset+1)) N (indices z)
    Proof Δ (issued N table (snapshot k S t) log f x z x v mark u v pc l w deps ctx ann kids) :=
  issue _ _ _ _ _ _ (.conjIntro (.conjLeft storedAt) (.conjLeft (.conjRight storedAt)))
    (freshRows fresh diag early)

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
