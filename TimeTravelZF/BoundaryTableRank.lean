import TimeTravelZF.BoundaryTableLiveLaw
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

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Direct
open ByTable (checks)

open Travel.Birth (boundedEdge)

def pairedRank (a b f : Term n) :
    Proof Δ (.eq (Denials.rank (joinCode 9 (joinCode 2 a b) (neg f))) (required f)) := by
  have small : Proof Δ (Internal.lower (.numeral 7) (.numeral 2)) :=
    withinNext (withinNext (withinNext (withinNext (withinNext (withinSelf _)))))
  have atom : Proof Δ (.eq (Denials.rank (joinCode 2 a b)) .zero) :=
    .conjRight (Links.Signature.atom (replaceBound (.refl _) (headEq _ _).symmEq small))
  have negEq := Denials.negRank (Δ := Δ) f
  have test := (mapTwo .sub negEq atom).eqTrans (subZero _)
  exact (Denials.pairRank _ _).eqTrans
    ((mapThree .ifZero test atom negEq).eqTrans (succBranch (Denials.rank f) _ _))

def nextDelivery
    (first : Proof Δ (delivered k driver g i table (neg f) t w (Env.obj w) u l A B c C D))
    (outer : Proof Δ (armed k driver g (.unary .succ i) table log
      (joinCode 9 (joinCode 2 a b) (neg f)) Y T R w (Env.obj w) v L I J E P Q))
    (cmd : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (.unary returnCode (packet T R (Env.obj w))))) :
    Proof Δ (delivered k driver g (.unary .succ i) table
      (joinCode 9 (joinCode 2 a b) (neg f)) T w (Env.obj w) v L I J E P Q) := by
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft first))
  have now := Proof.conjLeft (Proof.conjRight (Proof.conjLeft receipt))
  exact OrdinaryCall.fire outer (.conjLeft (.conjLeft first)) now
    (cmd.eqTrans (decodeCall outer (.refl _)))
    (replaceBound (.refl _) (pairedRank _ _ _).symmEq (roomAfter first (Denials.direct f)))

def carrySourceEdge (first : Proof Δ (delivered k driver g i table F t w M u l A B c C D))
    (left : Proof Δ (Inputs.inRange (Env.obj w) a)) (right : Proof Δ (Inputs.inRange (Env.obj w) b))
    (edge : Proof Δ (boundedEdge (snapshot k (here k driver g i).log (here k driver g i).board)
      (pt w a) (pt w b))) :
    let dst := here k driver g (.unary .succ i)
    let m := translated k u (Env.obj w)
    Proof Δ (boundedEdge (snapshot k dst.log dst.board) (Env.get m a) (Env.get m b)) := by
  have step := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft first)))
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have out := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight step))))
  exact Travel.Birth.moveEdge (Paste.viewEq k pages out)
    (Paste.reindex (OrdinaryCall.Copy.slotEq k u (.refl _) left)
      (OrdinaryCall.Copy.slotEq k u (.refl _) right) (Paste.copyEdge u _ edge))

end Direct
end Higher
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
