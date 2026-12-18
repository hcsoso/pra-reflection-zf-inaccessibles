import TimeTravelZF.BoundarySupplyRoofSend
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

def movedFlag (ar past : Term n)
    (eq : Proof Δ (.eq t (Merge.output k u b q)))
    (hx : Proof Δ (inBoard k b x))
    (flag : Proof Δ (.eq (Ledger.flagAt (paged past k b) x) .one)) :
    Proof Δ (.eq (Ledger.flagAt (paged ar k t) (Merge.image k u x)) .one) := by
  have hy := Reserve.moved u q hx
  have same := Identity.intro hx hy (Identity.copied u q hx)
  have ds := (Prefix.Check.dotsEq (Δ := Δ) ar k t).eqTrans
    (mapTwo (Lists.transform (Prefix.Check.reader k))
      (mapOne Lists.indices (mapOne (Machine.width k) eq)) eq)
  have rel := Projection.related (Prefix.Check.dotsEq past _ _) ds hx hy same
  exact (Proof.conjLeft rel).symmEq.eqTrans flag

def restoreRoof (α υ : Nat) (N p past table log L w : Term n)
    (land : Proof Δ (.eq t (Merge.output k u b q)))
    (hx : Proof Δ (inBoard k b x))
    (flag : Proof Δ (.eq (Ledger.flagAt (snapshot k past b) x) .one))
    (shape : Proof Δ (.eq f (formulaAt α υ)))
    (value : Proof Δ (.eq a (answerAt (Merge.image k u x)))) :
    Proof Δ (Paste.admitted N table (snapshot k p t) log L w f a
      (certificate α υ w (Merge.image k u x))) := by
  have eq := Paste.viewEq k (.refl p) land
  have moved := replaceBound (mapOne (Machine.width k) land).symmEq (.refl _) (Reserve.moved u q hx)
  have self := Paste.diagOf eq (Prefix.Check.live (archive k p) moved)
  have seen := movedFlag (archive k p) (archive k past) land hx flag
  exact .conjIntro (Context.useExact (ProofTree.relabel (.refl _) shape.symmEq value.symmEq
    (checked α υ N table log w self)))
    (.conjIntro (witnessed α υ L w self seen)
      (.conjIntro (inspected α υ w self) (geometry _ _ _ _ _ _)))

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
