import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastDeep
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
variable {dst : Row n}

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

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Service
namespace Least
open Ledger.Minimum (frame answer question removeBound ltPair)
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)

def verified (k : Nat) (labels N table p b s log bound y f x c : Term n) :=
  Formula.conj (Nested.tree k N table p b s log bound y f x c) (Synthesis.guards labels s c)

def inverse (A : Aux.F) (σ : Nat → Aux.Num) (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form (A.substN σ))) (val (form A))))
    (h : Proof Δ (verified k labels N table p b s log bound y (val (form (A.substN σ))) x c)) :
    Proof Δ (verified k labels N table p b s log bound v (val (form A)) x (NumericLift.rebuild A v x c)) := by
  have src := Proof.conjLeft h
  have dst := LeastLift.inverseCorrect A σ e link src
  have body := Proof.conjRight h
  have phy := LeastEdges.numbers A σ Signed.Term.var e src (.conjLeft (.conjLeft body))
  rw [Aux.subN_id] at phy
  have seen := LeastSlots.numbers (op := Nested.test k) (labels := labels) (N := N)
    (p := Nested.world table p b) (s := s) (log := pair log bound) (x := x) (c := c) A σ Signed.Term.var e
  rw [Aux.subN_id] at seen
  exact .conjIntro dst (.conjIntro
    (.conjIntro phy (seen link src (.conjRight (.conjLeft body))))
    (LeastDeep.numbers A σ link src (.conjRight body)))

/-- Keep the positive evidence and remove the intervening old bound slot.
The strict comparison comes from the left child of the very same reply. -/
def descend (A : Aux.F)
    (h : Proof Δ (verified k labels N table p b s log bound (Ledger.Minimum.frame w j) (question A) x c)) :
    Proof Δ (.conj (Internal.lower j (.unary .succ (lhs x)))
      (verified k labels N table p b s log bound (Ledger.Minimum.frame w (lhs x)) (val (form A)) (rhs (rhs x)) (Ledger.Minimum.answer A w x c))) := by
  have src := Proof.conjLeft h
  have d := Proof.conjRight h
  have pair := Proof.conjRight (Parametric.number src)
  have e := NumericLift.pairEq (Δ := Δ) (.lt (.var 0) (.var 1)) (A.substN (Aux.under Aux.nextVar))
  have tree := Parametric.relabel (.refl _) e (.refl _) pair
  have kids := Proof.conjRight (Parametric.split tree)
  have l := Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (Proof.conjLeft kids)
  have r := Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (Proof.conjRight kids)
  have safe := LeastEdges.split tree (LeastEdges.unpackNumber src (Proof.conjLeft (Proof.conjLeft d)))
  have deep := LeastDeep.split tree (LeastDeep.unpackNumber src (Proof.conjRight d))
  have seen := LeastSlots.split tree (LeastSlots.unpackNumber src (Proof.conjRight (Proof.conjLeft d)))
  have strict := ltPair (w := w) (j := j) (i := lhs x)
    (Proof.conjLeft (Proof.conjLeft (Nested.Right.ArithmeticCopy.read l (Proof.conjLeft deep))))
  exact .conjIntro strict (inverse A (Aux.under Aux.nextVar)
    (NumericLift.extendObjects true (lhs x) (.conjLeft (Env.extendEq true w j)))
    (removeBound A w (lhs x) j)
    (.conjIntro r (.conjIntro (.conjIntro (.conjRight safe) (.conjRight seen)) (.conjRight deep))))

def descendLaw (k : Nat) (A : Aux.F) (labels N table p b s log bound w j x c : Term n) :=
  Formula.imp (verified k labels N table p b s log bound (Ledger.Minimum.frame w j) (question A) x c)
    (.conj (Internal.lower j (.unary .succ (lhs x)))
      (verified k labels N table p b s log bound (Ledger.Minimum.frame w (lhs x)) (val (form A))
        (rhs (rhs x)) (Ledger.Minimum.answer A w x c)))

def descendInPRA (k : Nat) (A : Aux.F) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (descendLaw k A (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (descend A (.logical (.premise .zero)))

end Least
end Service

end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

end Labels

end Controller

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
