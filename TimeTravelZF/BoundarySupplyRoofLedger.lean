import TimeTravelZF.BoundarySupplyRoofReturn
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

def freshFlag (out : Proof Δ (effect k driver g i z j)) :
    let later := here k driver g (.unary .succ i)
    let y := width k (here k driver g i).board
    Proof Δ (.eq (Ledger.flagAt (snapshot k later.log later.board) y) .one) := by
  let later := here k driver g (.unary .succ i)
  let b := (here k driver g i).board
  let y := width k b
  have step := Proof.conjLeft out
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  have len := Proof.conjLeft (.conjRight (.conjRight out))
  have bound : Proof Δ (inBoard k later.board y) :=
    replaceBound len.symmEq (.refl _) (withinSelf _)
  have hit := (mapTwo (Machine.ordinary k) eq (Frame.debitWidth k b).symmEq).eqTrans
    (born _ _ _ _ _ _ _ _)
  exact leftField (Prefix.Check.ordinary (archive k later.log) bound hit)

def witnessed (α υ : Nat) (L w : Term n) (self : Proof Δ (agrees s y y))
    (flag : Proof Δ (.eq (Ledger.flagAt s y) .one)) :
    Proof Δ (Ledger.TreeCheck.ok L s (certificate α υ w y)) := by
  have e := Ledger.newPoint (Δ := Δ) w y
  have pos := replaceBound (.refl _) (mapOne .succ e.symmEq) (Proof.conjLeft self)
  have seen := (Proof.conjLeft (Ledger.reflex s e)).eqTrans flag
  exact Ledger.TreeCheck.object (Ledger.TreeCheck.combine
    (Ledger.TreeCheck.leaf (by decide)
      (Ledger.TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
    (Ledger.TreeCheck.combine
      (Ledger.TreeCheck.leaf (by decide) (.conjIntro (inactive (by decide)) <|
        .conjIntro (inactive (by decide)) (.conjIntro (.impIntro (PRA.under _ (.conjIntro pos seen)))
          (.conjIntro (inactive (by decide)) (inactive (by decide))))))
      (Ledger.TreeCheck.leaf (by decide)
        (Ledger.TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))))

def inspected (α υ : Nat) (w : Term n) (self : Proof Δ (agrees s y y)) :
    Proof Δ (Inspect.ok s (certificate α υ w y)) :=
  Inspect.object (Inspect.combine
    (Inspect.leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))
    (Inspect.combine (Inspect.leaf (by decide) (Atomic.ofRoof (Row.certify
      (Env.extend (.conjLeft self) (Env.emptyLive
        (extendBound (.conjLeft self) (incBound (fitOfGap (zeroAdd _)))))))))
      (Inspect.leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))))

open Ledger.Seal

def geometry (α υ : Nat) (L s w y : Term n) :
    Proof Δ (Geometry.ok L s (certificate α υ w y)) :=
  Geometry.object (Geometry.combine
    (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
    (Geometry.combine
      (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))
      (Geometry.leaf (by decide) (Geometry.other (by decide) (by decide) (by decide)))))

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
