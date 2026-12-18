import TimeTravelZF.BoundarySupplyHigherGrade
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

def finished (k α υ α₀ υ₀ : Nat) (init : Program 1) (step rest : Program 3)
    (p i q log L w xs cs u l A B c C D a : Term n) :=
  let driver := runCode init step rest
  let g := SourceBudget.input k p
  let tick := clockAt i
  let reduction := Launch.reduction k (compile k driver) (SourceBudget.fuel k)
  Formula.conj (reduction.legalAt p (Launch.amount (.unary .succ tick)))
    (.conj (reduction.legalAt p (Launch.amount (two tick)))
    (.conj (.eq (event init step g (two tick))
      (.ternary step (.unary .succ tick) (returning w (.numeral υ) cs a) g))
    (.conj (current k (compile k driver) g (two tick))
    (.conj (identityAt k driver g (two tick))
      (result k α υ α₀ υ₀ driver g tick q log L w (Env.get xs .zero)
        (Env.get cs .zero) u l A B c C D)))))

def close (rest : Program 3)
    (e : Proof Δ (.eq (event init step (SourceBudget.input k p) (clockAt i))
      (scanning w (.numeral υ) cs a)))
    (done : Proof Δ (result k α υ α₀ υ₀ (runCode init step rest) (SourceBudget.input k p)
      (clockAt i) q log L w (Env.get xs .zero) (Env.get cs .zero) u l A B c C D)) :
    Proof Δ (finished k α υ α₀ υ₀ init step rest p i q log L w xs cs u l A B c C D a) := by
  have prefix₁ := Proof.conjLeft (.conjLeft (.conjRight (.conjRight done)))
  have next := recover prefix₁
  exact .conjIntro (Launch.legalFrom (Launch.atRoot (Inputs.previous prefix₁)))
    (.conjIntro (Launch.legalFrom (Launch.atRoot prefix₁))
    (.conjIntro (after e) (.conjIntro (.conjLeft next) (.conjIntro (.conjRight next) done))))

def execute (rest : Program 3) (L : Term n)
    (old : Proof Δ (Inputs.passes (checkCode k (compile k (runCode init step rest)))
      (clockAt i) (SourceBudget.input k p)))
    (e : Proof Δ (.eq (event init step (SourceBudget.input k p) (clockAt i))
      (scanning w (.numeral υ) cs a)))
    (rows : Proof Δ (leafRows k α υ (runCode init step rest) Γ (SourceBudget.input k p)
      (clockAt i) q log w xs cs))
    (link : Proof Δ (registration k (runCode init step rest) (SourceBudget.input k p) (clockAt i)
      (Physical.note (TreeScan.rhs (Env.get cs .zero))) u l A B c C D))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel
      (here k (runCode init step rest) (SourceBudget.input k p) (clockAt i)).board)))
    (inside : Proof Δ (Frame.inside k
      (here k (runCode init step rest) (SourceBudget.input k p) (clockAt i)).board
      (pt w (.numeral α)) (pt w (.numeral υ))))
    (le : Proof Δ (Internal.lower
      (here k (runCode init step rest) (SourceBudget.input k p) (clockAt i)).grade
      (Denials.rank (Physical.source (TreeScan.rhs (Env.get cs .zero))))))
    (shape : Proof Δ (.eq (Physical.source (TreeScan.rhs (Env.get cs .zero))) (formulaAt α₀ υ₀))) :
    Proof Δ (finished k α υ α₀ υ₀ init step rest p i q log L w xs cs u l A B c C D a) := by
  have before := recover old
  have cost := unchanged (first k rest e) fuel (.conjLeft inside)
  exact close rest e (runPair L old (.conjLeft before) (.conjRight before) (readLeaf rows) link
    fuel inside (drawMode _ e) (tripMode _ e) (replaceBound cost.symmEq (.refl _) le) shape)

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
