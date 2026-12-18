import TimeTravelZF.BoundarySupplyHigherReader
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

def unchanged (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof j))))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (here k driver g i).board)))
    (fit : Proof Δ (slotBound k j)) :
    Proof Δ (.eq (here k driver g (.unary .succ i)).grade (here k driver g i).grade) := by
  have plan := roofPlan (debit (here k driver g i).board) (withinPrev fit)
  have out := (emitDraw k cmd).eqTrans (Command.drawEq (Frame.paid fuel) plan)
  have eq := (nextEq (Δ := Δ) k (compile k driver) g i).eqTrans (updateEq _ _ _ _)
  have written := Generate.first eq (leftField out) (leftField (rightField out))
  exact leftField (rightField (rightField (rightField written)))

def runCode (init : Program 1) (step rest : Program 3) := program (reader init step) rest

def ordinary (rest : Program 3)
    (h : Proof Δ (.eq (event init step g (clockAt i)) (pair (.unary .succ (.unary .succ x)) y))) :
    let driver := runCode init step rest
    Proof Δ (.eq (inputAt k driver g (clockAt i))
      (.ternary rest (clockAt i) (regs k driver g (clockAt i)) g)) :=
  (continueAt (schedule (reader init step) rest) i _ _).eqTrans (selectRest rest (ordinaryMode _ h))

def first (k : Nat) (rest : Program 3)
    (h : Proof Δ (.eq (event init step g (clockAt i)) (scanning w j cs a))) :
    Proof Δ (.eq (inputAt k (runCode init step rest) g (clockAt i))
      (askDraw (Permanent.roof (pt w j)))) :=
  command₁ (drawMode _ h)

def second (k : Nat) (rest : Program 3)
    (h : Proof Δ (.eq (event init step g (clockAt i)) (scanning w j cs a))) :
    let receiver := TreeScan.rhs (Env.get cs .zero)
    Proof Δ (.eq (inputAt k (runCode init step rest) g (.unary .succ (clockAt i)))
      (OrdinaryCall.request (Physical.note receiver) (Physical.source receiver))) :=
  command₂ (tripMode _ h)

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
