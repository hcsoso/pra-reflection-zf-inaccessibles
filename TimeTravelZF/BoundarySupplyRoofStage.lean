import TimeTravelZF.BoundarySupplyRoofPool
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

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

def stagedRow (step : Proof Δ (drawn k driver g i y j a e))
    (pass : Proof Δ (Inputs.passes (checkCode k (compile k driver)) (.unary .succ i) g))
    (old : Proof Δ (Entries.valid (Stage.test k driver)
      (Dependencies.context g i table log) row)) :
    Proof Δ (Entries.valid (Stage.test k driver) (Dependencies.context g
      (.unary .succ i) table log) row) := by
  have eq := unpair (Δ := Δ) row
  have data := Stage.decode ((mapTwo (Stage.test k driver) eq (.refl _)).eqTrans old)
  exact (mapTwo (Stage.test k driver) eq.symmEq (.refl _)).eqTrans
    (Stage.encode (pending step pass data))

def staged (step : Proof Δ (drawn k driver g i y j a e))
    (all : Proof Δ (Stage.ready k driver ledger dir g i table log book ctx deps ann kids slots)) :
    Proof Δ (Stage.ready k driver ledger dir g (.unary .succ i) table log book ctx deps ann kids slots) := by
  have hist := Proof.conjRight (.conjRight all)
  have rows := Proof.conjRight hist
  have list := Proof.conjRight rows
  have pass := passes (.conjLeft all) step
  exact .conjIntro pass (.conjIntro (.conjLeft (.conjRight step))
    (.conjIntro (.conjLeft hist) (.conjIntro (.conjLeft rows)
      (.conjIntro (Entries.build (.impIntro (stagedRow (PRA.under _ step) (PRA.under _ pass)
        (Entries.get (PRA.under _ (.conjLeft list)) (Inputs.available assumeEq))))) (.conjRight list)))))

end RoofStep
end Mobile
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
