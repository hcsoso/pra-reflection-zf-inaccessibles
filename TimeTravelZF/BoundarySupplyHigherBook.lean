import TimeTravelZF.BoundarySupplyHigherProgram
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

variable (hi : α < depth) (service : localRoofs υ ∈ Γ) (below : Aux.F.prec α υ ∈ Γ)
  (next : Aux.Der (depth+1) nums (nextContext α υ Γ))

open Theory.Compile.TowerReplay (start accept rules)

def bookEntry (path : Reach (Theory.Compile.TowerReplay.start k) bs (entrySite hi service below next)) :
    let leaf := instanceSite α υ depth nums Γ
    let key := keySite α υ depth nums Γ next.erase
    let call := receiverSite α υ depth nums Γ
    let resume : Site := ⟨Aux.Replay.lower next.erase (nextContext α υ Γ),
      depth+1,nums,nextContext α υ Γ⟩
    Proof Δ (.conj (provesAt (rules k) (code leaf) (val (Source.Quote.contextP leaf.gamma)))
      (.conj (provesAt (rules k) (code key) (val (Source.Quote.contextP key.gamma)))
      (.conj (provesAt (rules k) (code call) (val (Source.Quote.contextP call.gamma)))
        (provesAt (rules k) (code resume) (val (Source.Quote.contextP resume.gamma)))))) := by
  have key := path.append (keyPath hi service below next)
  exact .conjIntro (Theory.Compile.TowerReplay.accept (path.append (instancePath hi service below next)))
    (.conjIntro (Theory.Compile.TowerReplay.accept key)
      (.conjIntro (Theory.Compile.TowerReplay.accept (path.append (receiverPath hi service below next)))
        (Theory.Compile.TowerReplay.accept (key.append (continuePath _ _ _ _ _ _)))))

def leafRows (k α υ : Nat) (driver : Program 3) (Γ : Aux.Ctx)
    (g i q log w xs cs : Term n) :=
  rowsAt k driver g i q log w (val (Source.Quote.contextP (instanceForm α υ :: Γ))) xs cs

def readLeaf (rows : Proof Δ (leafRows k α υ driver Γ g i q log w xs cs)) :
    Proof Δ (atInstance k α υ driver g i q log w (Env.get xs .zero) (Env.get cs .zero)) := by
  have e := Library.Encode.cons (Library.Encode.ident (Δ := Δ) (Source.Quote.form (instanceForm α υ)))
    (Library.Encode.ident (Source.Quote.contextP Γ))
  have hit := (mapTwo Lists.lookup e (.refl .zero)).eqTrans (lookupFirst _ _)
  exact Context.take (Inputs.change (Inputs.value hit) (.refl _) (.refl _)
    (Inputs.atRow rows (Grid.inside hit)))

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
