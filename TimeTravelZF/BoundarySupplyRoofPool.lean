import TimeTravelZF.BoundarySupplyRoofRetain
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

def activeRow (step : Proof Δ (drawn k driver g i y j a e))
    (old : Proof Δ (Entries.valid (Mobile.test k driver)
      (Dependencies.context (pair g bound) i table log) row)) :
    Proof Δ (Entries.valid (Mobile.test k driver) (Dependencies.context (pair g bound)
      (.unary .succ i) table log) row) := by
  have eq := unpair (Δ := Δ) row
  have data := Mobile.decode ((mapTwo (Mobile.test k driver) eq (.refl _)).eqTrans old)
  have link := Proof.conjRight data
  exact (mapTwo (Mobile.test k driver) eq.symmEq (.refl _)).eqTrans
    (Mobile.encode (.conjIntro (.conjLeft data) (.conjIntro (.conjLeft link)
      (keep (.conjRight link) step))))

def allActive (step : Proof Δ (drawn k driver g i y j a e))
    (old : Proof Δ (live k driver g i table log bound pool)) :
    Proof Δ (live k driver g (.unary .succ i) table log bound pool) :=
  Entries.build (.impIntro (activeRow (PRA.under _ step)
    (Entries.get (PRA.under _ old) (Inputs.available assumeEq))))

def pending (step : Proof Δ (drawn k driver g i y j a e))
    (pass : Proof Δ (Inputs.passes (checkCode k (compile k driver)) (.unary .succ i) g))
    (old : Proof Δ (Stage.either k driver g i table log d f x t r w m u l A B c C D)) :
    Proof Δ (Stage.either k driver g (.unary .succ i) table log d f x t r w m u l A B c C D) := by
  refine casesOf old ?_ ?_
  · let prior := Dependencies.valid k (header g).budget (here k driver g i).log table log
      d f x t r w m u l A B c C D
    have data : Proof (prior :: Δ) prior := .logical (.premise .zero)
    have still := Saved.wait (PRA.under prior pass) (withinNext (withinSelf i)) (.conjRight data)
    exact .impIntro (.absurd (.impElim (.logical (.premise .zero))
      (PRA.under _ (.conjIntro (.conjLeft data) still))))
  · let active := Formula.conj (.eq d (size log)) (.conj (.eq B (.unary .succ A))
      (armed k driver g i table log f x t r w m u l A B c C D))
    have data : Proof (active :: Δ) active := .logical (.premise .zero)
    have link := Proof.conjRight data
    have next := keep (.conjRight link) (PRA.under _ step)
    exact .impIntro (PRA.under _ (.conjIntro (.conjLeft data)
      (.conjIntro (.conjLeft link) next)))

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
