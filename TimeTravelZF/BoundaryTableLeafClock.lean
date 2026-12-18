import TimeTravelZF.BoundaryTableReturnLaw
import TimeTravelZF.BoundaryMixedStart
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

namespace Fixed
variable {startTime : Program 1}

def serviceTime (startTime : Program 1) (g : Term n) :=
  Term.unary .succ (.unary startTime g)

def leafTime (startTime : Program 1) (g : Term n) :=
  two (two (two (two (two (two (two (serviceTime startTime g)))))))

def switchCode (startTime : Program 1) : Program 1 :=
  Inputs.Test.term (leafTime startTime (.var 0))

def switchCodeEq (startTime : Program 1) (g : Term n) :
    Proof Δ (.eq (.unary (switchCode startTime) g) (leafTime startTime g)) := by
  let σ : Fin 1 → Term n := Fin.cases g Fin.elim0
  have eq : (leafTime startTime (.var 0)).subst σ = leafTime startTime g := by
    simp only [leafTime,two,serviceTime,Term.subst_unary,Term.subst,σ,Fin.cases_zero]
  rw [← eq]
  exact Inputs.Test.termEq σ _

def argumentCode (k : Nat) (driver : Program 3) (startTime : Program 1) : Program 3 :=
  Inputs.Test.term (pointAtReturn k driver (.var 2) (serviceTime startTime (.var 2)))

set_option maxHeartbeats 1600000 in
def argumentEq (k : Nat) (driver : Program 3) (startTime : Program 1) (g i v w : Term n) :
    let y := pointAtReturn k driver g (serviceTime startTime g)
    Proof Δ (.eq (.ternary (argumentCode k driver startTime) i v g)
      (pt (Env.extended false w y) .zero)) := by
  let σ := triple i v g
  have boards := fun (N h u j : Term 3) (len : Nat) => (seriesSubst σ k N h u j len).2
  have eq : (pointAtReturn k driver (.var 2) (serviceTime startTime (.var 2))).subst σ =
      pointAtReturn k driver g (serviceTime startTime g) := by
    simp only [pointAtReturn,ChoiceBatch.savedAt,witnessPoint,Merge.image,Merge.count,width,
      Travel.size,here,regs,Generate.word,Generate.decode,header,serviceTime,two,debit,charge,pointer,controls,
      chargedBody,Target.body,Target.pair,parts,companions,fst,snd,pair,boards,
      Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
    all_goals rfl
  let y := pointAtReturn k driver g (serviceTime startTime g)
  have answer : Proof Δ (.eq (.ternary (argumentCode k driver startTime) i v g) y) := by
    unfold y
    rw [← eq]
    exact Inputs.Test.termEq σ _
  exact answer.eqTrans ((mapTwo getDefault (Proof.conjLeft (Env.extendEq false w y))
    (.refl .zero)).eqTrans (Env.first _ _)).symmEq

def scheduled (k : Nat) (driver : Program 3) (startTime : Program 1) :=
  Batch.Mixed.start (switchCode startTime) (compile k driver) (argumentCode k driver startTime)

end Fixed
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
