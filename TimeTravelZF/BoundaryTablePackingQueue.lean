import TimeTravelZF.BoundaryTablePackingRound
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

namespace TableCopy

namespace PhysicalBook
open Saved
open Saved.Dependencies (datum context fields terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage (indexOf)
variable {ledger dir vault shelf : Term n}

namespace Resume
open Track.Batch (packet)
variable {T Y Z : Term n}

open Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (callAtWidth computedCall cutGrade)
open Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Queue (cons event driverCode pop emit)
variable {init : Program 1} {advance rest : Program 3}

def schedule (x F tail : Term n) :=
  cons (askDraw (Permanent.roof .zero))
    (cons (askPair .zero) (cons (callAtWidth x (Denials.rank F)) tail))

def scheduleCode : Program 3 := Inputs.Test.term (schedule (.var 0) (.var 1) (.var 2))

def scheduleEq (x F tail : Term n) :
    Proof Δ (.eq (.ternary scheduleCode x F tail) (schedule x F tail)) := by
  let ys : Fin 3 → Term n := Fin.cases x (Fin.cases F (Fin.cases tail Fin.elim0))
  have eq := Inputs.Test.termEq (Δ := Δ) ys (schedule (.var 0) (.var 1) (.var 2))
  simp only [schedule,cons,askDraw,Permanent.roof,Source.cell,askPair,Command.ticket,
    callAtWidth,askTrip,addr,Denials.rank,pair,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst,ys,Fin.cases_zero] at eq
  exact eq

def queued (k : Nat) (init : Program 1) (advance rest : Program 3) (g i F tail : Term n) :=
  let driver := driverCode init advance rest
  Formula.eq (event init advance g i) (.ternary scheduleCode (width k (here k driver g i).board) F tail)

def commands (ok : Proof Δ (queued k init advance rest g i F z)) :
    let driver := driverCode init advance rest
    let j := Term.unary .succ i
    let h := Term.unary .succ j
    Proof Δ (.conj (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
      (.conj (.eq (inputAt k driver g j) (askPair .zero))
        (.conj (.eq (inputAt k driver g h) (callAtWidth (width k (here k driver g i).board) (Denials.rank F)))
          (.eq (event init advance g (.unary .succ h)) z)))) := by
  have first := ok.eqTrans (scheduleEq _ _ _)
  have pair := pop first
  have last := pop pair
  exact .conjIntro (Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Queue.emit k rest first) (.conjIntro (Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Queue.emit k rest pair)
    (.conjIntro (Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Queue.emit k rest last) (pop last)))

end Resume
end PhysicalBook
end TableCopy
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
