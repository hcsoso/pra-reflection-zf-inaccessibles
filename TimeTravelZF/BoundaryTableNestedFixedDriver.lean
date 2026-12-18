import TimeTravelZF.BoundaryTableNestedFixed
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
namespace Carrier
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Graded renaming fire → fireWith
open Denials (rank)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

def planAt (e : Bool) (k : Nat) (rest decide : Program 3) :=
  afterCode k (choose e k rest) (Control.dispatch true k decide)

def machineAt (e : Bool) (k : Nat) (init : Program 1) (rest decide : Program 3) :=
  driverFor k init (planAt e k rest decide) (choose e k rest)

def queueAt (e : Bool) (k : Nat) (init : Program 1) (rest decide : Program 3) (g i : Term n) :=
  pending k init (planAt e k rest decide) (choose e k rest) g i

def emit (eq : Proof Δ (.eq (queueAt one k init rest decide g i) (Control.callState ctx cs f log shelf))) :
    Proof Δ (.eq (inputAt k (machineAt one k init rest decide) g i)
      (request (note (selectedKey ctx cs f)) (formula one))) :=
  (runOutside eq).eqTrans (branchEq one k rest _ _ _ _ _ _ _ _)

def postMove (eq : Proof Δ (.eq (queueAt one k init rest decide g i) (Control.callState ctx cs f log shelf))) :
    Proof Δ (.eq (queueAt one k init rest decide g (.unary .succ i)) (Control.resumeState k g ctx cs f log shelf)) :=
  (post eq).eqTrans (Control.selected true k decide _ _ _ _ _ _ _ _)

def funding (e : Bool) (amount grade : Term n) : Formula n :=
  if e then .conj (Internal.lower amount (.unary .succ .one)) (Internal.lower grade .one)
  else .eq .zero .zero

def sufficient (e : Bool) (pay : Proof Δ (Internal.lower c (required f)))
    (extra : Proof Δ (funding e c H)) :
    Proof Δ (.conj (Internal.lower c (required (formula e))) (Internal.lower H (rank (formula e)))) := by
  have eq := (valueEq (Δ := Δ) e).symmEq
  refine .conjIntro (replaceBound (.refl _) (mapOne .succ eq) ?_) (replaceBound (.refl _) eq ?_)
  · cases e
    · exact extendBound pay (incBound (fitOfGap (zeroAdd _)))
    · exact .conjLeft extra
  · cases e
    · exact fitOfGap (zeroAdd _)
    · exact .conjRight extra

def gradeNeeded (e : Bool) (grade : Term n) : Formula n :=
  if e then Internal.lower grade .one else .eq .zero .zero

def fundFromTree (e : Bool)
    (paid : Proof Δ (Internal.lower c (.unary .succ (required f))))
    (grade : Proof Δ (gradeNeeded e H)) :
    Proof Δ (funding e c H) := by
  cases e
  · exact .refl _
  · exact .conjIntro (extendBound paid (incBound (incBound (fitOfGap (zeroAdd _))))) grade

def before (e : Bool) (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table log y ctx xs cs x shelf : Term n) :=
  let driver := machineAt e k init rest decide
  let g := SourceBudget.input k p
  let f := TreeScan.argument x
  Formula.conj (TreeScan.enabled clashRule scanner x ctx)
    (.conj (active k driver g i table log (size log) y ctx xs cs)
    (.conj (Store.holds k (header g).budget table (here k driver g i).log log shelf)
    (.conj (Inputs.passes (checkCode k (compile k driver)) i g)
    (.conj (.eq (queueAt e k init rest decide g i) (Control.callState ctx cs f log shelf))
    (.conj (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f))))
      (gradeNeeded e (here k driver g i).grade))))))

def after (e : Bool) (k : Nat) (init : Program 1) (rest decide : Program 3)
    (p i table log ctx cs x shelf : Term n) :=
  let driver := machineAt e k init rest decide
  let g := SourceBudget.input k p
  let f := TreeScan.argument x
  Formula.conj (Carrier.next k driver g i table log (size log) ctx cs f shelf (formula e))
    (.eq (queueAt e k init rest decide g (.unary .succ i)) (Control.resumeState k g ctx cs f log shelf))

variable {scanner : Program 3}
def verify (old : Proof Δ (before one k init rest decide scanner p i table log y ctx xs cs x shelf)) :
    Proof Δ (after one k init rest decide p i table log ctx cs x shelf) := by
  have hits := Proof.conjRight (clashElim (Proof.conjLeft old))
  have deny := Links.memberBridge (Proof.conjRight hits)
  have data := Proof.conjRight old
  have queue := Proof.conjRight (Proof.conjRight data)
  have ok := Proof.conjLeft queue
  have now := Proof.conjLeft
    (Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control.recover ok)
  have args := Proof.conjRight queue
  have nz := Proof.conjLeft (Proof.conjRight args)
  have setup := book (Proof.conjLeft data) deny nz
  have cost := sufficient one (actualCredit (Proof.conjLeft setup))
    (fundFromTree one (selectedSurplus (Proof.conjLeft data) deny) (.conjRight (.conjRight args)))
  exact .conjIntro (Carrier.advance (.conjLeft data) deny (Links.memberBridge (.conjLeft hits))
    nz ok now (emit (.conjLeft args)) (.conjLeft cost) (.conjRight cost) (.conjLeft (.conjRight data)))
    (postMove (.conjLeft args))

def transition (e : Bool) (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table log y ctx xs cs x shelf : Term n) :=
  Formula.imp (before e k init rest decide scanner p i table log y ctx xs cs x shelf)
    (after e k init rest decide p i table log ctx cs x shelf)

def fixedInPRA (e : Bool) (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) []
      ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all (transition e k init rest decide scanner
        (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (verify (.logical (.premise .zero)))

end Carrier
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
