import TimeTravelZF.BoundarySupplyHigherPool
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

def inputEdge (use : Proof Δ (Context.usable N p s log w (quoted α υ) x c))
    (ok : Proof Δ (Ledger.Physical.ok s c)) :
    Proof Δ (boundedEdge s (pt w (.numeral α)) (pt w (.numeral υ))) := by
  have tree := ProofTree.relabel (.refl _) (quoteEq α υ) (.refl _) (Proof.conjLeft use)
  have left := ProofTree.relabel (.refl _) (pairFields.left _ _) (.refl _)
    (Proof.conjLeft (.conjRight (ProofTree.split tree)))
  have root := Ledger.Physical.read left (.conjLeft (Ledger.Physical.split tree ok))
  have eq := (Proof.conjLeft (Proof.conjRight use)).symmEq
  have entry := Ledger.Physical.reindex (mapTwo getDefault eq (ProofTree.leftField 2 _ _))
    (mapTwo getDefault eq (ProofTree.rightField 2 _ _)) (Proof.conjLeft root)
  exact .impElim (.conjRight (.conjRight entry)) (headEq _ _)

def physicalRows (k α υ : Nat) (driver : Program 3) (Γ : Aux.Ctx)
    (g i xs cs : Term n) :=
  let row := here k driver g i
  Ledger.Physical.aligned (snapshot k row.log row.board)
    (val (Source.Quote.contextP (instanceForm α υ :: Γ))) xs cs

def inputAtHead (rows : Proof Δ (leafRows k α υ driver Γ g i q log w xs cs))
    (phys : Proof Δ (physicalRows k α υ driver Γ g i xs cs)) :
    let row := here k driver g i
    Proof Δ (boundedEdge (snapshot k row.log row.board)
      (pt w (.numeral α)) (pt w (.numeral υ))) := by
  have e := Library.Encode.cons (Library.Encode.ident (Δ := Δ) (Source.Quote.form (instanceForm α υ)))
    (Library.Encode.ident (Source.Quote.contextP Γ))
  have hit := (mapTwo Lists.lookup e (.refl .zero)).eqTrans (lookupFirst _ _)
  have test := Inputs.atRow phys (Grid.inside hit)
  exact inputEdge (readLeaf rows) ((Ledger.Physical.testEq _ _ _ _).symmEq.eqTrans test)

def unpackEdge (old : Proof Δ (boundedEdge (snapshot k p b) x y)) :
    Proof Δ (.conj (inBoard k b x) (.conj (inBoard k b y) (mem (down b) (pair x y)))) := by
  let ar := archive k p
  have len := Prefix.Check.countEq (Δ := Δ) ar k b
  exact .conjIntro (replaceBound len (.refl _) (.conjLeft old))
    (.conjIntro (replaceBound len (.refl _) (.conjLeft (.conjRight old)))
      (changeMem (mapOne .rightCode (Prefix.Check.graphEq ar k b).symmEq)
        (.conjRight (.conjRight old))))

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
