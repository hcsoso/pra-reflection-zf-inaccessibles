import TimeTravelZF.BoundaryTableNestedExecute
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

def scheduling (k : Nat) (rest decide : Program 3) :=
  afterCode k (dispatch false k rest) (dispatch true k decide)

def machineCode (k : Nat) (init : Program 1) (rest decide : Program 3) :=
  driverFor k init (scheduling k rest decide) (dispatch false k rest)

def atTime (k : Nat) (init : Program 1) (rest decide : Program 3) (g i : Term n) :=
  pending k init (scheduling k rest decide) (dispatch false k rest) g i

def emit (eq : Proof Δ (.eq (atTime k init rest decide g i) (callState ctx cs f log shelf))) :
    Proof Δ (.eq (inputAt k (machineCode k init rest decide) g i) (opcodeAt ctx cs f)) :=
  (runOutside eq).eqTrans (selected false k rest _ _ _ _ _ _ _ _)

def advance (eq : Proof Δ (.eq (atTime k init rest decide g i) (callState ctx cs f log shelf))) :
    Proof Δ (.eq (atTime k init rest decide g (.unary .succ i)) (resumeState k g ctx cs f log shelf)) :=
  (post eq).eqTrans (selected true k decide _ _ _ _ _ _ _ _)

def verify
    (old : Proof Δ (active k (machineCode k init rest decide) g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) (hit : Proof Δ (mem ctx f))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f)))))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k (machineCode k init rest decide))) i g))
    (now : Proof Δ (current k (compile k (machineCode k init rest decide)) g i))
    (eq : Proof Δ (.eq (atTime k init rest decide g i) (callState ctx cs f log shelf)))
    (le : Proof Δ (Internal.lower (here k (machineCode k init rest decide) g i).grade (Denials.rank f)))
    (store : Proof Δ (Store.holds k (header g).budget table (here k (machineCode k init rest decide) g i).log log shelf)) :
    Proof Δ (.conj (Store.next k (machineCode k init rest decide) g i table log bound ctx cs f shelf)
      (.eq (atTime k init rest decide g (.unary .succ i)) (resumeState k g ctx cs f log shelf))) :=
  .conjIntro (Store.stepProof old deny hit nz checked now (emit eq) le store) (advance eq)

def transition (k : Nat) (init : Program 1) (rest decide : Program 3) (g i table log bound y ctx xs cs f shelf : Term n) :=
  let driver := machineCode k init rest decide
  let z := selectedKey ctx cs f
  Formula.imp (active k driver g i table log bound y ctx xs cs)
    (.imp (mem ctx (Exit.neg f))
    (.imp (mem ctx f)
    (.imp (nonzeroTerm (Annotation.left (note z)))
    (.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (current k (compile k driver) g i)
    (.imp (.eq (atTime k init rest decide g i) (callState ctx cs f log shelf))
    (.imp (Internal.lower (here k driver g i).grade (Denials.rank f))
    (.imp (Store.holds k (header g).budget table (here k driver g i).log log shelf)
      (.conj (Store.next k driver g i table log bound ctx cs f shelf)
        (.eq (atTime k init rest decide g (.unary .succ i)) (resumeState k g ctx cs f log shelf)))))))))))

def transitionInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) : Proof (n := 0) []
    ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all (transition k init rest decide
      (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  unfold transition
  repeat apply Proof.impIntro
  exact verify (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))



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
