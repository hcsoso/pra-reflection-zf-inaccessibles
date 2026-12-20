import TimeTravelZF.BoundaryTIProvenanceFrozenDynamicLift
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace LeastDeep
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Right.ArithmeticCopy renaming read → readDeep
open Cert.Vault.Correspondence (agreement)
open NumericLift (castLink)
variable {op : Program 2}

open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize renaming formula → dynCode, shape → dynShape
def dynamicAtomic (params args₀ : List (Term n)) (d₁ d₂ : Nat) (A : F)
    (link : Proof Δ (agreement y v (dynCode params d₁ A) (dynCode args₀ d₂ A)))
    (old : Proof Δ (Parametric.valid op N p s log y (dynCode params d₁ A) x c))
    (h : Proof Δ (Deep.ok c)) (stop : Proof Δ (Cert.terminalTag (dynCode args₀ d₂ A))) :
    Proof Δ (Deep.ok (node (header (dynCode args₀ d₂ A) x v (pointer c)) .zero .zero)) :=
  Deep.make _ _ (.conjIntro (entry link (dynShape params args₀ d₁ d₂ A) old h)
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight stop))) assumeEq))))))

def dynamicNumbers {y v x c : Term n} (params args₀ : List (Term n)) (d₁ d₂ : Nat) (A : F)
    (link : Proof Δ (agreement y v (dynCode params d₁ A) (dynCode args₀ d₂ A)))
    (old : Proof Δ (Parametric.valid op N p s log y (dynCode params d₁ A) x c))
    (h : Proof Δ (Deep.ok c)) :
    Proof Δ (Deep.ok (DynamicLift.rebuild args₀ d₂ A v x c)) := by
  cases A
  case eq => exact dynamicAtomic params args₀ d₁ d₂ _ link old h (DynamicLift.terminal 0 (by decide) _)
  case mem => exact dynamicAtomic params args₀ d₁ d₂ _ link old h (DynamicLift.terminal 1 (by decide) _)
  case prec => exact dynamicAtomic params args₀ d₁ d₂ _ link old h (DynamicLift.terminal 2 (by decide) _)
  case roof => exact dynamicAtomic params args₀ d₁ d₂ _ link old h (DynamicLift.terminal 3 (by decide) _)
  case bank => exact dynamicAtomic params args₀ d₁ d₂ _ link old h (DynamicLift.terminal 4 (by decide) _)
  case row => exact dynamicAtomic params args₀ d₁ d₂ _ link old h (DynamicLift.terminal 5 (by decide) _)
  case numEq => exact dynamicAtomic params args₀ d₁ d₂ _ link old h (DynamicLift.terminal 6 (by decide) _)
  case lt => exact dynamicAtomic params args₀ d₁ d₂ _ link old h (DynamicLift.terminal 7 (by decide) _)
  case neg => exact dynamicAtomic params args₀ d₁ d₂ _ link old h (DynamicLift.terminal 8 (by decide) _)
  case conj A B =>
    have tree := old
    have chk := split tree h
    have kids := Proof.conjRight (Parametric.split tree)
    have nums := arithmeticPair link
    have l := dynamicNumbers params args₀ d₁ d₂ A (.conjLeft nums)
      (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft chk)
    have r := dynamicNumbers params args₀ d₁ d₂ B (.conjRight nums)
      (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight chk)
    exact castRoot (.refl _) (Deep.combine l r)
  case ex A =>
    have tree := old
    have nums := arithmeticObject (lhs x) (lhs x) link
    have sub := dynamicNumbers params args₀ d₁ d₂ A nums (.conjRight (.conjRight (Parametric.object tree))) (unpackObject tree h)
    exact castRoot (.refl _) (Deep.object sub)
  case exN A =>
    have tree := old
    have nums := Fusion.Form.openBoth (lhs x) link
    have sub := dynamicNumbers params args₀ (d₁+1) (d₂+1) A nums (.conjRight (Parametric.number tree)) (unpackNumber tree h)
    have root := entry link (dynShape params args₀ d₁ d₂ (.exN A)) old h
    exact castRoot (.refl _) (Deep.make _ _ (.conjIntro (Truth.cast (.refl _) (.refl _) root)
      (.conjIntro (inactive (by decide))
        (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ sub))))))
termination_by structural A

end LeastDeep
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
