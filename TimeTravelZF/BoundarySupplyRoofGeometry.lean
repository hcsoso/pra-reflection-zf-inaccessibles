import TimeTravelZF.BoundarySupplyRoofStage
import TimeTravelZF.BoundaryCommandAdvance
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

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

def effect (k : Nat) (driver : Program 3) (g i z j : Term n) :=
  let b := (here k driver g i).board
  let t := (here k driver g (.unary .succ i)).board
  let y := width k b
  Formula.conj (drawn k driver g i (Permanent.roof j) j .one
      (.binary (Machine.upperEdges k) (debit b) j))
    (.conj (SourceBudget.spent b t)
    (.conj (.eq (width k t) (.unary .succ y))
    (.conj (between k t z y j)
      (.conj (Frame.inside k t z j) (Frame.inside k t y j)))))

def provide (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof j))))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (here k driver g i).board)))
    (ok : Proof Δ (Frame.inside k (here k driver g i).board z j)) :
    Proof Δ (effect k driver g i z j) := by
  let b := (here k driver g i).board
  let N := (header g).budget
  let p := (here k driver g i).log
  let edges := Term.binary (Machine.upperEdges k) (debit b) j
  have step := atLevel now cmd fuel (.conjLeft ok)
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  have paid := Frame.atDebit ok
  have bounds := Proof.conjRight paid
  have result := intermediate N p (.conjLeft paid) (.conjLeft bounds) (.conjRight bounds)
  have actual := Selector.actualBetween (Frame.debitWidth k b) (Command.betweenEq eq result)
  have ctl := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans
    (Frame.pastControls k N p b j .one edges)
  have amount := (Proof.impElim (zeroCases _) fuel).eqTrans (mapOne .succ (leftField ctl).symmEq)
  have len := (mapOne (Machine.width k) eq).eqTrans (Frame.pastWidth k N p b j .one edges)
  exact .conjIntro step (.conjIntro (.conjIntro amount (rightField ctl))
    (.conjIntro len (.conjIntro actual
      (.conjIntro (Frame.afterDrawAt eq ok) (Frame.freshAt eq (.conjLeft ok) (withinSelf j))))))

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
