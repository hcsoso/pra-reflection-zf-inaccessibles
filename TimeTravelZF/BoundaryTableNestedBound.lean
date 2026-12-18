import TimeTravelZF.BoundaryTableNestedRestore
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

def raiseTree (le : Proof Δ (Internal.lower H bound))
    (old : Proof Δ (archived k N table p b log bound y f x c)) :
    Proof Δ (archived k N table p b log H y f x c) := by
  have high : Proof Δ (archived k N table p b log (larger H bound) y f x c) := by
    refine Parametric.Transport.preserve ?_ old
    unfold Parametric.Transport.Raised
    have eq : rise (larger H bound) = larger (rise H) (rise bound) := by
      simp only [rise,larger,Term.rename_ternary,Term.rename_binary]
    rw [riseWorld,risePair,risePair,eq]
    refine ⟨fun h => h,?_⟩
    intro Γ Y F X Z row
    have info := Nested.take row
    refine Nested.give (.conjIntro (.conjLeft info) (.impIntro ?_))
    let Q := Formula.eq (hd F) (.numeral 8)
    have packet := Proof.impElim (PRA.under Q (Proof.conjRight info)) assumeEq
    exact .conjIntro (extendBound (.conjRight (maxBounds _ _)) (.conjLeft packet)) (.conjRight packet)
  have small := (mapTwo .sub (Proof.refl bound) le.symmEq).eqTrans (subBound _ _)
  have eq : Proof Δ (.eq (larger H bound) H) :=
    (mapThree .ifZero small (.refl _) (.refl _)).eqTrans (zeroBranch _ _)
  have cfg := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl (Nested.world table p b))
    (mapTwo .pairCode (Proof.refl (snapshot k p b)) (mapTwo .pairCode (Proof.refl log) eq.symmEq)))
  exact .conjIntro (.conjLeft old) ((mapTwo (paramCourse (Parametric.step (Nested.test k)))
    (.refl c) cfg).eqTrans (.conjRight high))

def increase (le : Proof Δ (Internal.lower H bound))
    (old : Proof Δ (valid k N table p b log bound y ctx xs cs)) :
    Proof Δ (valid k N table p b log H y ctx xs cs) :=
  rows old (fun h => raiseTree (PRA.under _ le) h)

def address (z : Term n) := Links.number (refAt (fst z))

def originAt (old : Proof Δ (active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f))))) :
    let z := selectedKey ctx cs f
    Proof Δ (.conj (Internal.lower bound (.unary .succ (address z)))
      (.eq (Saved.board (here k driver g i).log log (address z)) (saved z))) := by
  have setup := book old deny nz
  have entry := Proof.conjRight (fromContext old deny)
  exact .conjIntro (.conjLeft (.conjRight entry))
    (Saved.locate (.conjLeft setup) (.conjLeft (.conjRight setup)))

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
