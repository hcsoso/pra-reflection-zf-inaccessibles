import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossGuard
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

namespace Cross
namespace Check
variable {args vals certs : Term n}

def value (t : Term n)
    (hit : Proof Δ (Return.ordinary k u (Annotation.origin t) (dot l .one h N C))) :
    Proof Δ (.eq (creditAt k t u) N) :=
  (mapOne Machine.Trip.credit (readDot (.refl _) (.refl _) hit)).eqTrans (Reserve.amount _ _ _ _)

def priceDot (eq : Proof Δ (.eq M N)) (hit : Proof Δ (Pages.dotAt k b N l r h .one)) :
    Proof Δ (Pages.dotAt k b M l r h .one) :=
  hit.eqTrans (mapOne .succ (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode eq.symmEq (.refl _))))))

def price (eq : Proof Δ (.eq M N)) (old : Proof Δ (saved k N b w)) :
    Proof Δ (saved k M b w) := by
  have tail := Proof.conjRight old
  have info := Proof.conjRight tail
  have dots := Proof.conjRight info
  have more := Proof.conjRight dots
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft tail)
    (.conjIntro (.conjLeft info) (.conjIntro (priceDot eq (.conjLeft dots))
      (.conjIntro (priceDot eq (.conjLeft more)) (.conjRight more)))))

def register (hit : Proof Δ (Return.ordinary k u (Annotation.origin t) (dot l .one h N C)))
    (old : Proof Δ (saved k N u (Annotation.frame t))) :
    Proof Δ (atRecord k t u) :=
  .impIntro (.impIntro (PRA.under _ (PRA.under _ (price (value t hit) old))))

def selectedLink (k : Nat) (N p b z : Term n) :=
  ChoiceBatch.linked k N p b (keyDot (note z)) (markDot (note z)) (Shelf.saved z)
    (Annotation.origin (note z)) (levelAt z) (Shelf.first z) (Shelf.second z) (amountAt z)
    (historyA z) (historyB z)

def recover (link : Proof Δ (selectedLink k N p b z))
    (zero : Proof Δ (.eq (Annotation.left (note z)) .zero))
    (five : Proof Δ (.eq (Service.mode (note z)) (.numeral 5)))
    (checked : Proof Δ (atRecord k (note z) (Shelf.saved z))) :
    Proof Δ (reserved k N z) :=
  price (value (note z) (ChoiceBatch.unpack link).pivot).symmEq
    (.impElim (.impElim checked zero) five)

def selection (k : Nat) (N p b w args vals certs f : Term n) :=
  let z := selectedKey args certs f
  Formula.imp (rows k (snapshot k p b) w args vals certs)
    (.imp (mem args (Exit.neg f))
    (.imp (selectedLink k N p b z)
    (.imp (.eq (Annotation.left (note z)) .zero)
    (.imp (.eq (Service.mode (note z)) (.numeral 5)) (reserved k N z)))))

def selectInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (selection k (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact recover (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))
    (select (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
          (.logical (.premise (.succ (.succ (.succ .zero))))))

end Check
end Cross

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
