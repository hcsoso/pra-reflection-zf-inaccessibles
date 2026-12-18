import TimeTravelZF.BoundaryTableNestedAcross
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
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

def transferAt (v a d pivot h z : Term n)
    (old : Proof Δ (matchesAt (snapshot k p b) r x y i j))
    (guard : Proof Δ (matchesAt probe r (mask x) (mask y) i j)) :
    Proof Δ (matchesAt (snapshot k p (Merge.output k v b (Travel.fields a d pivot h z))) r
      (translated k v x) (translated k v y) i j) := by
  refine .conjIntro (.conjLeft old) (.impIntro ?_)
  let P := Internal.lower i r
  have hit := Proof.impElim (.conjRight (PRA.under P old)) assumeEq
  have scope := Proof.impElim (.conjRight (PRA.under P guard)) assumeEq
  have actual := forced (.conjRight scope)
  have left := present (Proof.conjLeft actual)
  have right := present (Proof.conjRight actual)
  exact .conjIntro (.conjLeft hit) (Occurrence.transport
    (Copy.slotEq k v (.refl _) left) (Copy.slotEq k v (.refl _) right)
    (carryAgreement (archive k p) v a d pivot h z (.conjRight hit)))

def shiftRule (k : Nat) (f p b x y v a d pivot h z : Term n) :
    Joint.Rule (ObjectWalk.world f (snapshot k p b) x y)
      (ObjectWalk.world f probe (mask x) (mask y))
      (ObjectWalk.world f (snapshot k p (Merge.output k v b (Travel.fields a d pivot h z)))
        (translated k v x) (translated k v y)) where
  slot := by
    intro Γ r i l source guard
    exact (Joint.context _ _ _ _ r).give (transferAt v a d pivot h z
      ((Joint.context f (snapshot k p b) x y r).take source)
      ((Joint.context f probe (mask x) (mask y) r).take guard))

theorem riseTranslated (k : Nat) (v x : Term n) :
    rise (translated k v x) = translated k (rise v) (rise x) := by
  simp only [translated,Merge.count,size,fst,rise,Term.rename_binary,Term.rename_unary]

def joint (v a d pivot h z : Term n)
    (old : Proof Δ (Joint.valid f g (snapshot k p b) x y)) :
    Proof Δ (Joint.valid f g (snapshot k p (Merge.output k v b (Travel.fields a d pivot h z)))
      (translated k v x) (translated k v y)) := by
  refine .conjIntro ?_ (Pass.bindings (Copy.maskEq _ _ _) (Copy.maskEq _ _ _) (.conjRight old))
  refine Joint.prove (u := ObjectWalk.world f (snapshot k p b) x y)
    (v := ObjectWalk.world f probe (mask x) (mask y))
    (w := ObjectWalk.world f (snapshot k p (Merge.output k v b (Travel.fields a d pivot h z)))
      (translated k v x) (translated k v y)) ?_ (.conjLeft old) (.conjRight old)
  simp only [Joint.riseWorld,riseProbe,riseMask,Preserve.riseSnapshot,risePaste,riseTranslated]
  exact shiftRule _ _ _ _ _ _ _ _ _ _ _ _

end Right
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
