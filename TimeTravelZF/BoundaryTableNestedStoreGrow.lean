import TimeTravelZF.BoundaryTableNestedLookup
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
namespace Store

def changeBoard (eq : Proof Δ (.eq V b))
    (old : Proof Δ (valid k N table p b log bound y ctx xs cs)) :
    Proof Δ (valid k N table p V log bound y ctx xs cs) :=
  rows old (fun h => Nested.change (.refl _) (PRA.under _ eq) h)

def growArchive (a : Term n) (old : Proof Δ (holds k N table p log shelf)) :
    Proof Δ (holds k N table (savedPage p a) log shelf) := by
  refine build (.conjLeft old) ?_
  intro A j lt
  have data := read (PRA.under A old) lt
  have hit := Travel.Birth.old (cell a .zero) (Inputs.available (Proof.conjLeft data))
  exact .conjIntro (Grid.inside hit) (changeBoard (Inputs.value hit) (page a (.conjRight data)))

def write (hit : Proof Δ (.eq (Env.get log j) a))
    (pos : Proof Δ (.eq (Env.get shelf j) cs))
    (lt : Proof Δ (Inputs.inRange p (Saved.index a)))
    (old : Proof Δ (valid k N table p (Env.get p (Saved.index a)) log j
      (frameOf a) (ctxOf a) (xsOf a) cs)) :
    Proof Δ (condition k N table p log shelf j) := by
  have eq := Saved.indexCongr hit
  have row := mapOne .rightCode (mapOne .rightCode hit)
  have site := mapOne .leftCode row
  have ent := mapOne .leftCode (mapOne .rightCode row)
  have frame := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode site)))
  have data := mapOne .rightCode ent
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ eq.symmEq) lt)
    (changeBoard (mapTwo getDefault (.refl _) eq)
      (retag frame (mapOne .leftCode data) (mapOne .leftCode (mapOne .rightCode data)) pos old))

def keep (a cs : Term n) (old : Proof Δ (holds k N table p log shelf))
    (lt : Proof Δ (Inputs.inRange log j)) :
    Proof Δ (condition k N table p (Travel.snoc log a) (Travel.snoc shelf cs) j) := by
  have data := read old lt
  have inside := replaceBound (Proof.conjLeft old).symmEq (.refl _) lt
  exact write (Inputs.value (Travel.Birth.keep a (Inputs.available lt)))
    (Inputs.value (Travel.Birth.keep cs (Inputs.available inside)))
    (.conjLeft data) (extendLog a (.conjRight data))

def accept (ok : Proof Δ (condition k N table p log shelf j)) :
    Proof Δ (Inputs.ok (test k) j (params N table p log shelf)) := by
  rw [← inst] at ok
  exact (testEq _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k)).give ok)

def append (old : Proof Δ (holds k N table p log shelf))
    (lt : Proof Δ (Inputs.inRange p (Saved.index a)))
    (tail : Proof Δ (valid k N table p (Env.get p (Saved.index a)) log (size log)
      (frameOf a) (ctxOf a) (xsOf a) cs)) :
    Proof Δ (holds k N table p (Travel.snoc log a) (Travel.snoc shelf cs)) := by
  have len := Proof.conjLeft old
  have prior : Proof Δ (Inputs.passes (test k) (size log)
      (params N table p (Travel.snoc log a) (Travel.snoc shelf cs))) :=
    Inputs.certify (.impIntro (accept (keep a cs (PRA.under _ old) assumeEq)))
  have atEnd := (mapTwo getDefault (Proof.refl (Travel.snoc shelf cs)) len.symmEq).eqTrans
    (Inputs.value (Travel.Birth.last shelf cs))
  have last := write (Inputs.value (Travel.Birth.last log a)) atEnd lt (extendLog a tail)
  exact .conjIntro ((Travel.Birth.length _ _).eqTrans
      ((mapOne .succ len).eqTrans (Travel.Birth.length _ _).symmEq))
    ((mapTwo (Inputs.check (test k)) (Travel.Birth.length log a) (.refl _)).eqTrans
      ((Inputs.yes (accept last)).eqTrans prior))

end Store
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
