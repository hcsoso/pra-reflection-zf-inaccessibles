import TimeTravelZF.BoundarySupplyFirstPlay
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

/-- Draws on the current board pay first and then add one dot.
The level and edge list need not be those of the progress draw. -/
def drawn (k : Nat) (driver : Program 3) (g i y j a e : Term n) :=
  let b := (here k driver g i).board
  afterDraw k driver g i (fst b) (parts b) (companions b) (charge b) (Command.pointer b) y j a e

def atLevel (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof j))))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel (here k driver g i).board)))
    (fit : Proof Δ (slotBound k j)) :
    Proof Δ (drawn k driver g i (Permanent.roof j) j .one
      (.binary (Machine.upperEdges k) (debit (here k driver g i).board) j)) :=
  Command.draw now cmd (Frame.paid fuel) (roofPlan _ (withinPrev fit))

def keep (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (step : Proof Δ (drawn k driver g i y j a e)) :
    Proof Δ (armed k driver g (.unary .succ i) table log f x t r w m u l A B c C D) := by
  have next := Proof.conjRight (.conjRight (.conjRight step))
  have link := ChoiceBatch.unpack (Proof.conjLeft (.conjRight old))
  have advanced := link.pay.add .zero j a e
  have held := OrdinaryCall.birth (header g).budget .zero j a e
    (OrdinaryCall.pay (Proof.conjLeft old))
  exact .conjIntro (OrdinaryCall.change (Paste.viewEq k (.conjLeft next) (.conjRight next)) held)
    (.conjIntro (advanced.change (.conjLeft next) (.conjRight next)).give (.conjRight (.conjRight old)))

def passes (old : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (step : Proof Δ (drawn k driver g i y j a e)) :
    Proof Δ (Inputs.passes (checkCode k (compile k driver)) (.unary .succ i) g) :=
  (Inputs.yes (giveGuard (.conjLeft step))).eqTrans old

def directory (old : Proof Δ (state k driver ledger dir g i table log book f x t r w m u l A B c C D))
    (step : Proof Δ (drawn k driver g i y j a e)) :
    Proof Δ (state k driver ledger dir g (.unary .succ i) table log book f x t r w m u l A B c C D) := by
  have run := Proof.conjRight (.conjRight old)
  have data := Proof.conjRight (.conjRight run)
  have pass := passes (.conjLeft run) step
  have calls := through pass (withinNext (withinSelf i)) (Proof.conjLeft data)
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
    (.conjIntro pass (.conjIntro (.conjLeft (.conjRight step))
      (.conjIntro calls (.conjIntro (.conjLeft (.conjRight data))
        (keep (.conjRight (.conjRight data)) step))))))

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
