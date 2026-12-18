import TimeTravelZF.BoundarySupplyHigherActive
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

def commandOf (rest : Program 3)
    (old : Proof Δ (ready k (runCode init step rest) g (clockAt i) table log f x cs W u l A B c C D))
    (e : Proof Δ (.eq (event init step g (clockAt i)) (scanning w j cs a))) :
    Proof Δ (.eq (inputAt k (runCode init step rest) g (.unary .succ (clockAt i)))
      (OrdinaryCall.request (entryNote cs) f)) :=
  (second k rest e).eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapOne gradeCode (shape old)) (.refl _)))

def deliveredAt (k : Nat) (driver : Program 3) (g i table f cs W u l A B c C D : Term n) :=
  OrdinaryCall.delivered k driver g (.unary .succ i) table f (entryNote cs) W
    (entryImages cs) u l A B c C D

def deliver (rest : Program 3)
    (old : Proof Δ (ready k (runCode init step rest) g (clockAt i) table log f x cs W u l A B c C D))
    (e : Proof Δ (.eq (event init step g (clockAt i)) (scanning w j cs a)))
    (prefix₀ : Proof Δ (Inputs.passes (checkCode k (compile k (runCode init step rest))) (clockAt i) g))
    (now : Proof Δ (current k (compile k (runCode init step rest)) g (clockAt i)))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (here k (runCode init step rest) g (clockAt i)).board)))
    (fit : Proof Δ (slotBound k (pt w j))) :
    Proof Δ (deliveredAt k (runCode init step rest) g (clockAt i) table f cs W u l A B c C D) := by
  have cmd := first k rest e
  have draw := atLevel now cmd fuel fit
  have grade := unchanged cmd fuel fit
  exact OrdinaryCall.fire (RoofStep.keep (.conjRight old) draw) (RoofStep.passes prefix₀ draw)
    (.conjLeft (.conjRight draw)) (commandOf rest old e)
    (replaceBound grade.symmEq (.refl _) (.conjLeft old))

def shiftedPool (k : Nat) (g pool cs u l A B c C D : Term n) :=
  let z := entryNote cs
  let ticket := ChoiceBatch.pasteData (header g).budget (markDot z) (Annotation.origin z) l A B c C D
  Mobile.image k pool u ticket

def preserveSmaller (rest : Program 3)
    (active : Proof Δ (Mobile.live k (runCode init step rest) g (clockAt i) table log bound pool))
    (e : Proof Δ (.eq (event init step g (clockAt i)) (scanning w j cs a)))
    (now : Proof Δ (current k (compile k (runCode init step rest)) g (clockAt i)))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (here k (runCode init step rest) g (clockAt i)).board)))
    (fit : Proof Δ (slotBound k (pt w j)))
    (land : Proof Δ (deliveredAt k (runCode init step rest) g (clockAt i) table f cs W u l A B c C D))
    (le : Proof Δ (Internal.lower (Denials.rank f) bound)) :
    Proof Δ (Mobile.live k (runCode init step rest) g (two (clockAt i)) table log bound
      (shiftedPool k g pool cs u l A B c C D)) :=
  Mobile.move (allActive (atLevel now (first k rest e) fuel fit) active) land le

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
