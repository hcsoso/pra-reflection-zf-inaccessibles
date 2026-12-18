import TimeTravelZF.BoundaryTableNestedDestination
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

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Transfer

namespace Dest
open Cert.Vault.Special.Mixed (item guarded selectLive selectZero extract)
variable {gate : Program 1}
open Depth.Ledger
open Support.Check (which)
open Support.Check.Scope (bodyOf argsOf selection)
variable {labels : Term n}

/-- The conclusion records the actual formula and saved frame, so that
a minimum handler can use the checked parameters of the selected row. -/
def minimum (t r : Term n) : List Aux.F → Formula n
  | [] => .falsum
  | A :: L => .imp (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)).neg
      (minimum t r L)

def introduce {A : Aux.F} {L : List Aux.F} (member : A ∈ L)
    (h : Proof Δ (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r))) :
    Proof Δ (minimum t r L) := by
  match L with
  | [] => contradiction
  | B :: L =>
    by_cases eq : A = B
    · subst B
      exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h)))
    · exact .impIntro (PRA.under _ (introduce ((List.mem_cons.mp member).resolve_left eq) h))

def setData (N s labels t r : Term n) :=
  let w := Annotation.frame t
  Formula.conj (SetLog.applies (Links.target t r))
    (.conj (Support.Check.Scope.shape w)
    (.conj (Support.Check.Origin.emptyData (Links.context r) (Annotation.deps t) (Links.notes r) (children r))
    (.conj (Support.Check.Origin.fact N labels (sourceF r) (which w)
      (bodyOf w) (argsOf w) (Exit.key w))
      (Support.Check.condition N (fst s) (Annotation.page t) (Annotation.left t) w))))

def regular (t r : Term n) :=
  Seal.Regular.Gate.matchesRow (sourceF r) (Annotation.frame t) (Links.context r)
    (Annotation.page t) (Annotation.pivot t)

def classified (N s labels t r : Term n) :=
  Formula.conj (nonzeroTerm (fst (Annotation.frame t)))
    (.conj (Internal.lower (Travel.credit (Annotation.pivot t)) (required (sourceF r)))
      (.imp (minimum t r Minimum.Gate.catalog).neg
        (.imp (setData N s labels t r).neg (regular t r))))

def classify (safe : Proof Δ (sites Seal.Back.replayGate log))
    (pages : Proof Δ (SetLog.valid N s labels log))
    (hit : Proof Δ (pointsTo log bound f t r))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) :
    Proof Δ (classified N s labels t r) := by
  have guard := fetch safe hit zero
  have success := (fundingTest _ (Links.number r) (sourceF r) (Annotation.origin t) (Annotation.pivot t)
    (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.page t) (Links.context r)
    (Annotation.deps t) (Links.notes r) (children r)).elim (Proof.conjRight guard)
  refine .conjIntro (.conjLeft guard) (.conjIntro (.conjLeft success) ?_)
  refine Minimum.Gate.inspect Minimum.Gate.catalog (Proof.conjRight success) ?_ ?_
  · intro A member
    have e : Proof (Formula.eq (.unary (Minimum.Gate.code A) (Links.target t r)) .one :: Δ)
        (minimum t r Minimum.Gate.catalog) :=
      introduce member (Minimum.Gate.read A assumeEq)
    exact .impIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ e))))
  · let P := Formula.eq (.unary (SetLog.choose Seal.Regular.Gate.code) (Links.target t r)) .one
    have h : Proof (P :: Δ) P := assumeEq
    refine .impIntro (SetLog.split h ?_ ?_)
    · let Q := SetLog.applies (Links.target t r)
      have yes : Proof (Q :: P :: Δ) Q := assumeEq
      have data := SetLog.fetch (PRA.under Q (PRA.under P pages)) (PRA.under Q (PRA.under P hit))
        (PRA.under Q (PRA.under P zero)) yes
      have e : Proof (Q :: P :: Δ) (setData N s labels t r) :=
        .conjIntro yes (.conjIntro data.shape (.conjIntro data.empty (.conjIntro data.fact data.pages)))
      exact .impIntro (.impIntro (.impIntro (.absurd
        (.impElim (.logical (.premise .zero)) (PRA.under _ (PRA.under _ e))))))
    · have e : Proof (Formula.eq (.unary Seal.Regular.Gate.code (Links.target t r)) .one :: P :: Δ)
          (regular t r) := Seal.Regular.Gate.read assumeEq
      exact .impIntro (.impIntro (.impIntro (PRA.under _ (PRA.under _ e))))

def classifyInPRA : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all
      (.imp (sites Seal.Back.replayGate (.var 4))
      (.imp (SetLog.valid (.var 7) (.var 6) (.var 5) (.var 4))
      (.imp (pointsTo (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (.imp (.eq (Annotation.left (.var 1)) .zero)
        (classified (.var 7) (.var 6) (.var 5) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (classify (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) assumeEq))))

def atDelivery
    (safe : Proof Δ (sites Seal.Back.replayGate log))
    (pages : Proof Δ (SetLog.valid N s labels log))
    (done : Proof Δ (deliveredAt k init rest decide scanner p i table log ctx cs f shelf x)) :
    let z := selectedKey ctx cs f
    Proof Δ (classified N s labels (note z) (refAt (fst z))) := by
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight done))
  exact classify safe pages (.conjLeft data) (.conjLeft (.conjRight data))

end Dest

end Transfer

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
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
