import TimeTravelZF.BoundarySupplyHigherTracked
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

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)

namespace Waiting

def formOf (z : Term n) := fst (snd (fst (fst z)))
def noteOf (z : Term n) := fst (fst (snd (fst z)))
def imagesOf (z : Term n) := snd (snd (snd (fst z)))
def packetOf (z : Term n) := packet (noteOf z) (refOf z) (imagesOf z)

def selected (pool h i F a : Term n) :=
  let z := Env.get pool h
  Formula.conj (tracks pool h i) (.conj (.eq (formOf z) F) (.eq a (packetOf z)))

def selectDatum (hit : Proof Δ (Travel.slot pool h (datum j f x t r w m u l A B c C D)))
    (idx : Proof Δ (.eq (Links.number r) i))
    (form : Proof Δ (.eq f F)) (tag : Proof Δ (.eq a (packet t r m))) :
    Proof Δ (selected pool h i F a) := by
  have eq := Inputs.value hit
  have ref := readRef eq
  have part := rightField (leftField eq)
  have note := leftField (leftField part)
  have images := rightField (rightField part)
  have value := leftField (rightField (leftField (leftField eq)))
  have code := mapTwo .pairCode note (mapTwo .pairCode ref images)
  exact .conjIntro (.conjIntro (Grid.inside hit) ((mapOne .leftCode ref).eqTrans idx))
    (.conjIntro (value.eqTrans form) (tag.eqTrans code.symmEq))

def firstSelection (old : Proof Δ (installed k driver g i table pc F l log w xs ctx ann kids)) :
    let entry := freshItem k driver g i pc F l log w xs ctx ann kids
    Proof Δ (selected (Travel.snoc .zero entry) (size .zero) (size log) F
      (cutPacket k driver g i pc F l log w xs ctx ann kids)) :=
  selectDatum (.conjRight old) (pairFields.left _ _) (.refl _) (.refl _)

def selectedHit (old : Proof Δ (selected pool h i F a)) :
    let z := Env.get pool h
    Proof Δ (Travel.slot pool h (datum (fst (fst (fst z))) F (snd (snd (fst (fst z))))
      (noteOf z) (refOf z) (fst (snd (snd (fst z)))) (imagesOf z) (fst (fst (snd z)))
      (fst (snd (fst (snd z)))) (snd (snd (fst (snd z)))) (fst (fst (snd (snd z))))
      (snd (fst (snd (snd z)))) (fst (snd (snd (snd z)))) (snd (snd (snd (snd z)))))) := by
  let z := Env.get pool h
  have hit := Inputs.available (Proof.conjLeft (Proof.conjLeft old))
  have e := Proof.conjLeft (Proof.conjRight old)
  have left := mapTwo .pairCode (.refl (fst (fst (fst z))))
    (mapTwo .pairCode e (.refl (snd (snd (fst (fst z))))))
  refine hit.eqTrans (mapOne .succ ((unpair z).symmEq.eqTrans ?_))
  exact mapTwo .pairCode (mapTwo .pairCode left (.refl _)) (.refl _)

end Waiting
end Control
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
