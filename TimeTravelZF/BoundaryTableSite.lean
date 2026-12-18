import TimeTravelZF.BoundaryTableFlightLaw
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

open Source.Quote (form contextP addr)
open Library.Encode (Builds ident cons raw)
variable (hi : α < depth) (service : localRoofs υ ∈ Γ) (below : Aux.F.prec α υ ∈ Γ)
  (next : Aux.Der (depth+1) nums (nextContext α υ Γ))

def orderForm (α υ : Nat) : Term n := joinCode 2 (.numeral α) (.numeral υ)

def buildOrder (α υ : Nat) : Builds Δ (form (.prec α υ)) (orderForm α υ) :=
  Library.Encode.tag 2 (Library.Encode.join (numeralEquation Library.Encode.args α)
    (numeralEquation Library.Encode.args υ))

def buildHigher (α υ : Nat) : Builds Δ (form (higher α υ)) (formulaAt α υ) :=
  Library.Encode.tag 10 (Library.Encode.ident (form (higherBody α υ)))

def hitOrder (below : Aux.F.prec α υ ∈ Γ) :
    Proof Δ (mem (val (contextP Γ)) (orderForm α υ)) :=
  Links.memberBridge (Library.Encode.presentAt (.refl _) below (buildOrder α υ))

def splitSite (α υ depth nums : Nat) (Γ : Aux.Ctx) : Site :=
  let P := Aux.F.prec α υ
  let B := (higher α υ).neg
  ⟨.split P B (.clash P) (.clash B),depth,nums,B :: P :: (instanceForm α υ).neg :: Γ⟩

def orderSite (α υ depth nums : Nat) (Γ : Aux.Ctx) : Site :=
  let P := Aux.F.prec α υ
  ⟨.clash P,depth,nums,P.neg :: (instanceForm α υ).neg :: Γ⟩

theorem splitPath :
    Reach (entrySite hi service below next) [true,false,false] (splitSite α υ depth nums Γ) :=
  .right (.left (.left .here))

theorem orderPath :
    Reach (entrySite hi service below next) [true,true] (orderSite α υ depth nums Γ) :=
  .right (.right .here)

def flightCell (f l o h Z U ctx a b : Term n) :=
  let atom := joinCode 2 a b
  let F := joinCode 9 atom (neg f)
  let row := TreeScan.push (neg F) ctx
  let bctx := TreeScan.push atom row
  let H := cutCell f (TreeScan.push (neg (neg f)) row) h Z
  let keep := unaryCell 1 (TreeScan.push (neg (neg f)) row) (TreeScan.push (neg (neg f)) bctx) H
  cutCell F ctx l (cutCell atom row (cutCell (neg f) bctx o keep) U)

def concreteCell (α υ depth nums : Nat) (Γ : Aux.Ctx) (child : Aux.Tree) : Term n :=
  flightCell (formulaAt α υ) (code (instanceSite α υ depth nums Γ))
    (code (splitSite α υ depth nums Γ)) (code (keySite α υ depth nums Γ child))
    (code (receiverSite α υ depth nums Γ)) (code (orderSite α υ depth nums Γ))
    (val (contextP Γ)) (.numeral α) (.numeral υ)

set_option maxHeartbeats 800000 in
def entryEq : Proof Δ (.eq (code (entrySite hi service below next))
    (concreteCell α υ depth nums Γ next.erase)) := by
  have P := buildOrder (Δ := Δ) α υ
  have f := buildHigher (Δ := Δ) α υ
  have B := Library.Encode.tag 8 f
  have E := Library.Encode.tag 9 (Library.Encode.join P B)
  have base := Library.Encode.ident (Δ := Δ) (contextP Γ)
  have row := Library.Encode.cons (Library.Encode.tag 8 E) base
  have bctx := Library.Encode.cons P row
  have fork := Library.Encode.cons (Library.Encode.tag 8 B) row
  let key := keySite α υ depth nums Γ next.erase
  let leaf := instanceSite α υ depth nums Γ
  let recvr := receiverSite α υ depth nums Γ
  let split := splitSite α υ depth nums Γ
  let other := orderSite α υ depth nums Γ
  have inner := Library.Encode.two f fork (Library.Encode.ident (addr key.tree key.gamma)) (Library.Encode.ident (addr recvr.tree recvr.gamma))
  have keep := Library.Encode.one 1 fork (Library.Encode.cons (Library.Encode.tag 8 B) bctx) inner
  have branch := Library.Encode.two B bctx (Library.Encode.ident (addr split.tree split.gamma)) keep
  have right := Library.Encode.two P row branch (Library.Encode.ident (addr other.tree other.gamma))
  exact Library.Encode.two E base (Library.Encode.ident (addr leaf.tree leaf.gamma)) right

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
