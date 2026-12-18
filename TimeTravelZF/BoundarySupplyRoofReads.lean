import TimeTravelZF.BoundarySupplyRoofWalk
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

def readEndpoint (reg : Proof Δ (registered k N p b receiver u l A B c C D))
    (use : Proof Δ (Context.usable N q (snapshot k p b) log w (tagTerm 8 f) x receiver))
    (points : Proof Δ (pointMatch (snapshot k p b) (imageList receiver) w r a)) :
    Proof Δ (readsAt b C receiver (Paste.Route.pointAt receiver r) (Paste.Route.liveAt receiver r) (pt w a)) := by
  have call := Context.call (g := f) use
  have data := Track.read (Proof.conjLeft call)
  have payload := Proof.conjRight (Proof.conjRight (Proof.conjRight data.acc.value))
  have live := (Denials.unpack (Proof.conjLeft payload)).live
  have hist := Paste.Route.historyEq (ChoiceBatch.unpack reg) live.key
  have frame := Context.branchEnv (Δ := Δ) (Annotation.counter (Physical.note receiver))
    (Annotation.frame (Physical.note receiver))
  have old := Paste.Route.selected data.rows (Proof.conjLeft points)
  have idx := mapTwo getDefault (Proof.conjLeft frame) (Proof.refl r)
  have hit := (mapTwo Lists.lookup hist.symmEq idx).eqTrans old
  have len := (mapOne Lists.size hist.symmEq).eqTrans live.shape.length
  have pos := replaceBound len (.refl _) (Grid.inside hit)
  have graph := mapOne .leftCode (Prefix.Check.graphEq (Δ := Δ) (archive k p) k b)
  exact .conjIntro pos (.conjIntro hit
    (changeMem graph.symmEq (.conjLeft (.conjRight (.conjRight (.conjRight points))))))

def readBoth (reg : Proof Δ (registration k driver g (.unary .succ i)
      (Physical.note receiver) u l A B c C D))
    (caller : Proof Δ (receiverAt k α υ driver g i q log w x receiver))
    (shape : Proof Δ (.eq (Physical.source receiver) (formulaAt α₀ υ₀))) :
    Proof Δ (alignedAt k α₀ υ₀ driver g i receiver C
      (Paste.Route.liveAt receiver (.numeral α₀)) (Paste.Route.liveAt receiver (.numeral υ₀))
      (pt w (.numeral α)) (pt w (.numeral υ))) := by
  let mid := here k driver g (.unary .succ i)
  have call := Context.call (g := formulaAt α υ) caller
  have eq := Proof.conjRight (Proof.conjRight call)
  have both := bothPoints (Paste.Route.keySelf (archive k mid.log) (ChoiceBatch.unpack reg))
    (Paste.Route.changeSource shape (Proof.conjRight eq))
  exact .conjIntro (readEndpoint reg caller (.conjLeft both))
    (readEndpoint reg caller (.conjRight both))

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
