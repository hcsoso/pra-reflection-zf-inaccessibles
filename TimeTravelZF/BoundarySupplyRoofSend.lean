import TimeTravelZF.BoundarySupplyRoofService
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

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Lowering Travel.Anchor Travel.Exit Travel.Reindex in
def sendNull (m : Term n) :
    Proof Δ (.eq (.binary sendCode (tagTerm 0 .zero) m) (tagTerm 0 .zero)) := by
  let addr := tagTerm 0 (.zero : Term n)
  let ys := TreeScan.input addr (.binary (paramTable Env.sendStep) addr m) m
  have e : Proof Δ (.eq (.app (.proj 0) ys) addr) := .equation (.proj 0 ys)
  have tag := (Script.Scan.firstEq e).eqTrans (headEq _ _)
  have body := (moreEq e).eqTrans (tailEq _ _)
  refine (courseEquation Env.sendStep addr m).eqTrans ?_
  unfold Env.sendStep
  exact binaryComp .nodeCode _ _ ys tag (takeLt 0 _ tag body)

def sendRoof (u : Term n) (high : Proof Δ (Internal.lower y (.numeral k))) :
    Proof Δ (.eq (.binary sendCode (answerAt y) (Merge.count u)) (answerAt (Merge.image k u y))) := by
  let m := Merge.count u
  let d := tagTerm 0 (.zero : Term n)
  let key := tagTerm 1 (TreeScan.push y .zero)
  have inc := (Permanent.shifted m high).symmEq
  have blank := sendNull (Δ := Δ) m
  have row := (Travel.Multi.sendRow (TreeScan.push y .zero) m).eqTrans
    (mapTwo .nodeCode (.refl _) ((shiftCons _ _ _).eqTrans (mapTwo .nodeCode inc (shiftNil m))))
  have rhs := (sendPair key d m).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode row blank))
  have body := (sendPair d (evidencePair key d) m).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode blank rhs))
  exact (Travel.Multi.sendObj y (evidencePair d (evidencePair key d)) m).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode inc body))

def transmit (b : Term n)
    (link : Proof Δ (registered k N (Generate.decode v).log (Generate.decode v).board receiver u l A B c C D)) :
    Proof Δ (.eq (.ternary (Paste.sendAt k) v receiver (answerAt (width k b)))
      (answerAt (Merge.image k u (width k b)))) :=
  (Paste.emitArgument _ link).eqTrans (sendRoof u (fitOfGap (widthEq k b).symmEq))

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
