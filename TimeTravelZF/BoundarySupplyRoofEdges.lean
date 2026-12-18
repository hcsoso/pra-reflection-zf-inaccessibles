import TimeTravelZF.BoundarySupplyRoofExecute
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

structure Endpoint (Δ : List (Formula n)) (k : Nat) (u b a v A B : Term n) where
  live : Term n
  reads : Domain Δ k u b a v A A live
  incoming : Proof Δ (inBoard k b B)
  same : Proof Δ (Return.same b live B)

def forward (par : Endpoint Δ k u b a v A B) (d r y : Term n) :
    let q := Travel.fields a d v r y
    Proof Δ (mem (eqPart (width k (joined k u b q)) (glued k u b q))
      (pair A (Merge.image k u B))) := by
  let q := Travel.fields a d v r y
  have left := leftBound b q par.reads.saved
  have mid := rightBound u q par.reads.current
  have right := rightBound u q par.incoming
  exact Ledger.Floyd.compose (Ledger.Floyd.completed _ _) left mid right mid
    (glueStep left mid (par.reads.link d r y))
    (glueStep mid right (rightLink k u a d v r y par.same))

def backward (par : Endpoint Δ k u b a v A B) (d r y : Term n) :
    let q := Travel.fields a d v r y
    Proof Δ (mem (eqPart (width k (joined k u b q)) (glued k u b q))
      (pair (Merge.image k u B) A)) := by
  let q := Travel.fields a d v r y
  have left := leftBound b q par.reads.saved
  have mid := rightBound u q par.reads.current
  have right := rightBound u q par.incoming
  exact Ledger.Floyd.compose (Ledger.Floyd.completed _ _) right mid left mid
    (reverseStep mid right (rightLink k u a d v r y par.same))
    (reverseStep left mid (par.reads.link d r y))

def fromClass (hx : Proof Δ (Internal.lower d (.unary .succ x)))
    (hz : Proof Δ (Internal.lower d (.unary .succ z)))
    (link : Proof Δ (mem (eqPart d g) (pair x y)))
    (hit : Proof Δ (mem a (pair y z))) :
    Proof Δ (mem (snd (sat d g a)) (pair x z)) := by
  have self := changeMem (satEq d g a).symmEq (Grid.reflexive g a hz)
  exact changeMem ((downEq d g a).eqTrans (Grid.closeEq _ _))
    (Grid.through hx hz (Grid.edge hx hz (arrowPass link self hit)) d)

def transferLower (land : Landing Δ k u b (Travel.fields a d v r y) t)
    (par : Endpoint Δ k u b a v A B) (hz : Proof Δ (inBoard k b Z))
    (edge : Proof Δ (mem (down b) (pair B Z))) :
    Proof Δ (mem (down t) (pair A (Merge.image k u Z))) := by
  let ticket := Travel.fields a d v r y
  have graph := land.graph.eqTrans ((Merge.diagramEq _ _ _ _).eqTrans (Permanent.closeEq _ _ _ _))
  exact changeMem (mapOne .rightCode graph) (fromClass (leftBound b ticket par.reads.saved)
    (rightBound u ticket hz) (forward par d r y) (catLeft _ (rightArrow k u ticket edge)))

def transferUpper (land : Landing Δ k u b (Travel.fields a d v r y) t)
    (par : Endpoint Δ k u b a v A B) (hz : Proof Δ (inBoard k b Z))
    (edge : Proof Δ (mem (down b) (pair Z B))) :
    Proof Δ (mem (down t) (pair (Merge.image k u Z) A)) := by
  let ticket := Travel.fields a d v r y
  have graph := land.graph.eqTrans ((Merge.diagramEq _ _ _ _).eqTrans (Permanent.closeEq _ _ _ _))
  exact changeMem (mapOne .rightCode graph) (alongClass (rightBound u ticket hz)
    (leftBound b ticket par.reads.saved) (catLeft _ (rightArrow k u ticket edge)) (backward par d r y))

def transferRoof (land : Landing Δ k u b q t)
    (hit : Proof Δ (Return.ordinary k b x (dot i .one m c h))) :
    Proof Δ (.eq (.binary (Machine.roof k) t (Merge.image k u x)) .one) :=
  ordinaryRoof (land.ordinary ((rightOrdinary u q hit).eqTrans
    (mapOne .succ (Reserve.update _ _ _ _ _ _ _))))

def transferBoth (land : Landing Δ k u b (Travel.fields a d v r y) t)
    (lower : Endpoint Δ k u b a v A B) (upper : Endpoint Δ k u b a v C D)
    (hz : Proof Δ (inBoard k b Z))
    (hit : Proof Δ (Return.ordinary k b Z (dot i .one m c h)))
    (before : Proof Δ (between k b B Z D)) :
    Proof Δ (between k t A (Merge.image k u Z) C) :=
  .conjIntro (transferRoof land hit) (.conjIntro
    (transferLower land lower hz (.conjLeft (.conjRight before)))
    (transferUpper land upper hz (.conjRight (.conjRight before))))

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
