import TimeTravelZF.BoundarySupplyHigherChildren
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


def sentValue (k : Nat) (driver : Program 3) (g i receiver : Term n) :=
  Term.ternary (Paste.sendAt k) (regs k driver g (.unary .succ i)) receiver
    (answerAt (width k (here k driver g i).board))

def childFrame (k : Nat) (driver : Program 3) (g i receiver : Term n) :=
  Env.extended false (Paste.resumed receiver) (TreeScan.lhs (sentValue k driver g i receiver))

def sentTree (k α υ : Nat) (driver : Program 3) (g i receiver u : Term n) :=
  certificate α υ (Paste.resumed receiver) (Merge.image k u (width k (here k driver g i).board))

def landed (k : Nat) (driver : Program 3) (g i : Term n) :=
  let dst := here k driver g (two i)
  snapshot k dst.log dst.board

def witnessEq (out : Proof Δ (effect k driver g i z j))
    (reg : Proof Δ (registration k driver g i (Physical.note receiver) u l A B c C D)) :
    Proof Δ (.eq (TreeScan.lhs (sentValue k driver g i receiver))
      (Merge.image k u (width k (here k driver g i).board))) := by
  have eq := transmit (here k driver g i).board (carryLink (.conjLeft out) reg)
  exact (mapOne .leftCode (mapOne .rightCode (mapOne .pred eq))).eqTrans (ProofTree.leftField 3 _ _)

def checkedReturn (out : Proof Δ (effect k driver g i (pt w (.numeral α)) (pt w (.numeral υ))))
    (reg : Proof Δ (registration k driver g i (Physical.note (TreeScan.rhs t)) u l A B c C D))
    (eq : Proof Δ (.eq (Physical.source (TreeScan.rhs t)) (formulaAt α₀ υ₀)))
    (done : Proof Δ (Higher.result k α υ α₀ υ₀ driver g i q log L w x t u l A B c C D)) :
    Proof Δ (checkedAt (header g).budget q (landed k driver g i) log L (Paste.resumed (TreeScan.rhs t))
      (Physical.source (TreeScan.rhs t)) (sentValue k driver g i (TreeScan.rhs t))
      (sentTree k α₀ υ₀ driver g i (TreeScan.rhs t) u)) := by
  have trip := Proof.conjRight done
  have mid := Proof.conjLeft trip
  have recv := callerAt (α := α) (υ := υ) (r := .zero) (Proof.conjLeft mid)
    (lookupFirst _ _) (lookupFirst _ _)
  have link := carryLink (.conjLeft out) reg
  have match₀ := readBoth link recv eq
  have phys := physicalAfter out (.conjLeft (.conjRight mid)) link (.conjLeft (.conjRight trip)) match₀
  exact .conjIntro (.conjRight (.conjRight trip)) phys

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
