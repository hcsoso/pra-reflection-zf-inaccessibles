import TimeTravelZF.BoundaryTableNestedSafeStep
import TimeTravelZF.BoundaryTablePageRelease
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

namespace Safe
open Support.Check (rep)
open Support.Check.Scope (oneArg twoArgs)
open Support.Check.Origin (emptyData colHole charge)

def insertion (side : Bool) (N s labels t r : Term n) :=
  let w := Annotation.frame t
  Formula.conj (.eq (which w) (.numeral (Pages.sideTag side)))
    (.conj (oneArg (rep w) (argsOf w) (bodyOf w)) (Pages.released side N s labels t r))

def collection (N s t r : Term n) :=
  let w := Annotation.frame t
  let c := bodyOf w
  Formula.conj (.eq (which w) (.numeral 5))
    (.conj (twoArgs (rep w) (argsOf w) c)
    (.conj (Support.Check.demandAt N (fst s) (Annotation.page t) w .one)
    (.conj (.eq (sourceF r) (colHole (fst c) (snd c)))
    (.conj (Internal.lower N (Support.Check.Origin.charge (snd c)))
    (.conj (emptyData (Links.context r) (Annotation.deps t) (Links.notes r) (children r))
      (guarded Support.Check.Scope.gate w (Links.target t r)))))))

def options (N s labels t r : Term n) :=
  Formula.imp (insertion false N s labels t r).neg
    (.imp (insertion true N s labels t r).neg (collection N s t r))

def release (nz : Proof Δ (nonzeroTerm (fst (Annotation.frame t))))
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (data : Proof Δ (setData N s labels t r)) :
    Proof Δ (options N s labels t r) := by
  have sh := Proof.conjLeft (Proof.conjRight data)
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sh))
  have ar := Proof.conjRight form
  have rest := Proof.conjRight (Proof.conjRight data)
  have ending := Proof.conjIntro (Proof.conjLeft rest) (Proof.conjIntro nz (Proof.conjLeft data))
  have src := Proof.conjRight (Proof.conjLeft (Proof.conjRight rest))
  have read := Proof.impElim (.conjRight (.conjRight rest)) zero
  have left : Proof Δ (.imp (.eq (which (Annotation.frame t)) (.numeral 3))
      (insertion false N s labels t r)) :=
    .impIntro (.conjIntro assumeEq (.conjIntro (.impElim (PRA.under _ (.conjLeft ar)) assumeEq)
      (.conjIntro (.impElim (PRA.under _ (.conjLeft read)) assumeEq)
        (.conjIntro (.impElim (PRA.under _ (.conjLeft src)) assumeEq) (PRA.under _ ending)))))
  have right : Proof Δ (.imp (.eq (which (Annotation.frame t)) (.numeral 4))
      (insertion true N s labels t r)) :=
    .impIntro (.conjIntro assumeEq (.conjIntro (.impElim (PRA.under _ (.conjLeft (.conjRight ar))) assumeEq)
      (.conjIntro (.impElim (PRA.under _ (.conjLeft (.conjRight read))) assumeEq)
        (.conjIntro (.impElim (PRA.under _ (.conjLeft (.conjRight src))) assumeEq) (PRA.under _ ending)))))
  have last : Proof Δ (.imp (.eq (which (Annotation.frame t)) (.numeral 5)) (collection N s t r)) := by
    apply Proof.impIntro
    have h := Proof.impElim (PRA.under (.eq (which (Annotation.frame t)) (.numeral 5))
      (Proof.conjRight (Proof.conjRight src))) assumeEq
    exact .conjIntro assumeEq (.conjIntro (.impElim (PRA.under _ (.conjRight (.conjRight ar))) assumeEq)
      (.conjIntro (.impElim (PRA.under _ (.conjRight (.conjRight read))) assumeEq)
        (.conjIntro (.conjLeft h) (.conjIntro (.conjRight h) (PRA.under _ ending)))))
  refine .impIntro (.impIntro (.impElim (PRA.under _ (PRA.under _ last))
    (.impElim (.impElim (PRA.under _ (PRA.under _ (.conjLeft form))) ?_) ?_)))
  · exact .impIntro (.impElim (.logical (.premise (.succ (.succ .zero))))
      (.impElim (PRA.under _ (PRA.under _ (PRA.under _ left))) assumeEq))
  · exact .impIntro (.impElim (.logical (.premise (.succ .zero)))
      (.impElim (PRA.under _ (PRA.under _ (PRA.under _ right))) assumeEq))

def routes (N s labels t r : Term n) :=
  Formula.imp (minimum t r Minimum.Gate.catalog).neg
    (.imp (options N s labels t r).neg (regular t r))

def routeProof (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (cl : Proof Δ (classified N s labels t r)) :
    Proof Δ (routes N s labels t r) := by
  have h := Proof.conjRight (Proof.conjRight cl)
  refine .impIntro (.impIntro (.impElim (.impElim (PRA.under _ (PRA.under _ h))
    (.logical (.premise (.succ .zero)))) (.impIntro ?_)))
  exact .impElim (.logical (.premise (.succ .zero)))
    (release (PRA.under _ (PRA.under _ (PRA.under _ (.conjLeft cl))))
      (PRA.under _ (PRA.under _ (PRA.under _ zero))) (.logical (.premise .zero)))

def routed (k : Nat) (init : Program 1) (rest decide : Program 3)
    (p i log ctx cs f labels : Term n) :=
  let g := SourceBudget.input k p
  let row := here k (compiled k init rest decide) g (.unary .succ i)
  let z := selectedKey ctx cs f
  Formula.conj (selected k init rest decide p i log ctx cs f labels)
    (routes (header g).budget (snapshot k row.log row.board) labels (note z) (refAt (fst z)))

def deliver (safe : Proof Δ (ready k init rest decide p i labels log))
    (done : Proof Δ (deliveredAt k init rest decide scanner p i table log ctx cs f shelf x)) :
    Proof Δ (routed k init rest decide p i log ctx cs f labels) := by
  have sel := arrive safe done
  have ptr := Proof.conjRight (Proof.conjRight (Proof.conjRight done))
  exact .conjIntro sel (routeProof (.conjLeft (.conjRight ptr)) (.conjRight sel))

def deliverInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
    .imp (ready k init rest decide (.var 9) (.var 8) (.var 0) (.var 6))
      (.imp (deliveredAt k init rest decide scanner (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1))
      (routed k init rest decide (.var 9) (.var 8) (.var 6) (.var 5) (.var 4) (.var 3) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (deliver (.logical (.premise (.succ (.zero)))) (.logical (.premise .zero))))

end Safe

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
