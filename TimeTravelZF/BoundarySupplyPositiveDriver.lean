import TimeTravelZF.BoundarySupplyPositiveEntry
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

/-- The top cut and then the object witness each take one progress draw.
Subsequent calls use the original clock. -/
def second (rest : Program 3) : Program 3 :=
  Program.ifZero.apply₃ (Program.pred.apply₁ (.proj 0)) Ordinary.tick rest

def driverFor (rest : Program 3) := SourceBudget.leading (second rest)

def atWitness (rest : Program 3) (v g : Term n) :
    Proof Δ (.eq (.ternary (driverFor rest) .one v g) (askDraw (Permanent.roof .zero))) := by
  let ys := triple .one v g
  have pred := (unaryComp (Δ := Δ) .pred (.proj 0) ys (.equation (.proj 0 ys))).eqTrans (predSucc .zero)
  exact (SourceBudget.laterCommand (second rest) .zero v g).eqTrans
    ((ternaryComp .ifZero _ Ordinary.tick rest ys pred (Ordinary.tickEq .one v g)
      (.refl _)).eqTrans (zeroBranch _ _))

def later (rest : Program 3) (i v g : Term n) :
    Proof Δ (.eq (.ternary (driverFor rest) (.unary .succ (.unary .succ i)) v g)
      (.ternary rest (.unary .succ (.unary .succ i)) v g)) := by
  let ys := triple (.unary .succ (.unary .succ i)) v g
  have pred := (unaryComp (Δ := Δ) .pred (.proj 0) ys (.equation (.proj 0 ys))).eqTrans (predSucc (.unary .succ i))
  exact (SourceBudget.laterCommand (second rest) (.unary .succ i) v g).eqTrans
    ((ternaryComp .ifZero _ Ordinary.tick rest ys pred (.refl _) (.refl _)).eqTrans (succBranch _ _ _))

def advance (old : Proof Δ (state k driver ledger dir g i table log book f x t r w m u l A B c C D))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h)) :
    Proof Δ (state k driver ledger dir g (.unary .succ i) table log book f x t r w m u l A B c C D) := by
  have run := Proof.conjRight (.conjRight old)
  have now := Proof.conjLeft (.conjRight run)
  have data := Proof.conjRight (.conjRight run)
  have paid := SourceBudget.pay now cmd ok
  have pass := (Inputs.yes (giveGuard (.conjLeft paid))).eqTrans (.conjLeft run)
  have calls := through pass (withinNext (withinSelf i)) (Proof.conjLeft data)
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
    (.conjIntro pass (.conjIntro (.conjLeft (.conjRight paid))
      (.conjIntro calls (.conjIntro (.conjLeft (.conjRight data))
        (retain (.conjRight (.conjRight data)) now cmd ok))))))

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
