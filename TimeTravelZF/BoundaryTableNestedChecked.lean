import TimeTravelZF.BoundaryTableNestedTransition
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

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

variable {shelf : Term n}
namespace Control
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback renaming control → commandState
variable {init : Program 1} {rest decide : Program 3}

def before (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table log y ctx xs cs x shelf : Term n) :=
  let driver := machineCode k init rest decide
  let g := SourceBudget.input k p
  let f := TreeScan.argument x
  Formula.conj (TreeScan.enabled clashRule scanner x ctx)
    (.conj (active k driver g i table log (size log) y ctx xs cs)
    (.conj (Store.holds k (header g).budget table (here k driver g i).log log shelf)
    (.conj (Inputs.passes (checkCode k (compile k driver)) i g)
    (.conj (.eq (atTime k init rest decide g i) (callState ctx cs f log shelf))
    (.conj (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f))))
      (Internal.lower (here k driver g i).grade (Denials.rank f)))))))

def after (k : Nat) (init : Program 1) (rest decide : Program 3)
    (p i table log ctx cs x shelf : Term n) :=
  let driver := machineCode k init rest decide
  let g := SourceBudget.input k p
  let f := TreeScan.argument x
  Formula.conj (Store.next k driver g i table log (size log) ctx cs f shelf)
    (.eq (atTime k init rest decide g (.unary .succ i)) (resumeState k g ctx cs f log shelf))

variable {scanner : Program 3}
def checked (old : Proof Δ (before k init rest decide scanner p i table log y ctx xs cs x shelf)) :
    Proof Δ (after k init rest decide p i table log ctx cs x shelf) := by
  have hits := Proof.conjRight (clashElim (Proof.conjLeft old))
  have data := Proof.conjRight old
  have queue := Proof.conjRight (Proof.conjRight data)
  have ok := Proof.conjLeft queue
  have now := Proof.conjLeft
    (Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control.recover ok)
  have args := Proof.conjRight queue
  exact verify (.conjLeft data) (Links.memberBridge (.conjRight hits)) (Links.memberBridge (.conjLeft hits))
    (.conjLeft (.conjRight args)) ok now (.conjLeft args) (.conjRight (.conjRight args))
    (.conjLeft (.conjRight data))

def checkedLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table log y ctx xs cs x shelf : Term n) :=
  Formula.imp (before k init rest decide scanner p i table log y ctx xs cs x shelf)
    (after k init rest decide p i table log ctx cs x shelf)

def checkedInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) []
      ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all (checkedLaw k init rest decide scanner
        (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (checked (.logical (.premise .zero)))

end Control
end Shelf
end Nested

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
