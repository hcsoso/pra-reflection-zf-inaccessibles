import TimeTravelZF.BoundarySupplyFirstProgram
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

namespace Positive
open Theory.Compile Aux.Boundary
variable {body : Term n}

namespace FirstCut

def environment (k : Nat) : Term n := Env.extended false Reindex.emptyFrame (.numeral k)

def inFrame (k : Nat) (b : Term n) :
    Proof Δ (Env.live (width (k+1) b) (Env.obj (environment k))) := by
  have hi := Permanent.within b (k := k+1) (i := .numeral k)
    (Δ := Δ) (Raise.numeralLe (k+1) (k+1) (Nat.le_refl _))
  have lo := extendBound hi (Raise.numeralLe 1 (k+1) (by omega))
  exact Env.objectLive (Env.liveMap Ledger.emptyObjects (Env.emptyLive lo)) hi

def transportFunds (e : Proof Δ (.eq x y)) (old : Proof Δ (SourceBudget.funds N b x)) :
    Proof Δ (SourceBudget.funds N b y) := by
  have d := SourceBudget.depthEq e
  have le := replaceBound (.refl _) d (withinSelf _)
  have mono := Ordinary.liftBy 5 (Ordinary.doubleMono (Ordinary.doubleMono le))
  have entry := Proof.conjLeft old
  exact .conjIntro (.conjIntro (.conjLeft entry) (extendBound (.conjRight entry) mono))
    (replaceBound (.refl _) (SourceBudget.demandEq e) (.conjRight old))

def part (k : Nat) (p : Term n) :
    Proof Δ (Placement.part (sourceTable (k+1) p) (address k p) (cell k)) :=
  Placement.place (Placement.expand (placement k p) (mapOne tableCode (instruction k)))

end FirstCut
end Positive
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
