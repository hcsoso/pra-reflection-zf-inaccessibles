import TimeTravelZF.BoundaryTableQueue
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

namespace Queue
variable {init : Program 1} {step rest : Program 3}

def block (x H z : Term n) :=
  cons (askDraw (Permanent.roof .zero)) (
  cons (askPair .zero) (
  cons (askDraw (Permanent.roof .zero)) (
  cons (askPair .zero) (
  cons (askDraw (Permanent.roof .zero)) (
  cons (askPair .zero) (
  cons (callAtWidth (afterCutWidth x) H) (
  cons (callAtWidth x H) z)))))))

def blockCode : Program 3 := Inputs.Test.term (block (.var 0) (.var 1) (.var 2))

def blockEq (x H z : Term n) : Proof Δ (.eq (.ternary blockCode x H z) (block x H z)) := by
  have eq := Inputs.Test.termEq (Δ := Δ) (triple x H z) (block (.var 0) (.var 1) (.var 2))
  simp only [block,cons,askDraw,askPair,callAtWidth,afterCutWidth,two,askTrip,
    Command.ticket,addr,Permanent.roof,Source.cell,pair,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst_zero,Term.subst,triple,Fin.cases_zero] at eq
  exact eq

def script (k : Nat) (driver : Program 3) (g i x H : Term n) :=
  Formula.conj (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.conj (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.conj (.eq (inputAt k driver g (two i)) (askDraw (Permanent.roof .zero)))
    (.conj (.eq (inputAt k driver g (.unary .succ (two i))) (askPair .zero))
    (.conj (.eq (inputAt k driver g (two (two i))) (askDraw (Permanent.roof .zero)))
    (.conj (.eq (inputAt k driver g (.unary .succ (two (two i)))) (askPair .zero))
    (.conj (.eq (inputAt k driver g (two (two (two i)))) (callAtWidth (afterCutWidth x) H))
    (.eq (inputAt k driver g (.unary .succ (two (two (two i))))) (callAtWidth x H))))))))

def play (k : Nat) (rest : Program 3)
    (start : Proof Δ (.eq (event init step g i) (.ternary blockCode x H z))) :
    Proof Δ (.conj (script k (driverCode init step rest) g i x H)
      (.eq (event init step g (two (two (two (two i))))) z)) := by
  have s₀ := start.eqTrans (blockEq _ _ _)
  have s₁ := pop s₀
  have s₂ := pop s₁
  have s₃ := pop s₂
  have s₄ := pop s₃
  have s₅ := pop s₄
  have s₆ := pop s₅
  have s₇ := pop s₆
  have s₈ := pop s₇
  exact .conjIntro (.conjIntro (emit k rest s₀) (.conjIntro (emit k rest s₁) (.conjIntro (emit k rest s₂) (.conjIntro (emit k rest s₃) (.conjIntro (emit k rest s₄) (.conjIntro (emit k rest s₅) (.conjIntro (emit k rest s₆) (emit k rest s₇)))))))) s₈
end Queue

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
