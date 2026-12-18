import TimeTravelZF.BoundaryTableNestedServiceControl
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

def pendingAt (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx cs shelf : Term n) :=
  state k init (send k rest) (updateAt decide) scanner p i table pc x log w xs ctx cs shelf

def deliveredAt (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table log ctx cs f shelf origin : Term n) :=
  let g := SourceBudget.input k p
  let d := compiled k init rest decide
  let j := Term.unary .succ i
  let z := selectedKey ctx cs f
  Formula.conj (Service.after k d g i table log (size log) ctx cs f shelf)
    (.conj (holds k scanner p log)
    (.conj (reserve k d p j)
    (.conj (Links.pointsTo log (size log) (source z) (note z) (refAt (fst z)))
    (.conj (.eq (Annotation.left (note z)) .zero)
      (.eq (queue k init (send k rest) (updateAt decide) g j)
        (tagged 9 (pair (regs k d g j) (pair (Control.callState ctx cs f log shelf) origin))))))))

def run {args terms certs : Term n}
    (old : Proof Δ (pendingAt k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (rows : Proof Δ (active k (compiled k init rest decide) (SourceBudget.input k p)
      i table log (size log) w args terms certs))
    (deny : Proof Δ (mem args (Exit.neg f))) (hit : Proof Δ (mem args f))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (cmd : Proof Δ (.eq (.unary selectCode (branch pc x w ctx xs cs log shelf))
      (waiting (Control.callState args certs f log shelf) (branch pc x w ctx xs cs log shelf)))) :
    Proof Δ (deliveredAt k init rest decide scanner p i table log args certs f shelf
      (branch pc x w ctx xs cs log shelf)) := by
  have checked := Proof.conjLeft (Proof.conjLeft old)
  have saved := Proof.conjRight old
  have extra := Proof.conjRight saved
  have moves := trace ((Proof.conjRight extra).eqTrans cmd)
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft old))))
  have store := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight frame)))
  have done := Service.cross rows deny hit checked (Proof.conjLeft (recoverCurrent checked))
    (Proof.conjLeft moves) (Proof.conjLeft extra) store
  have receipt := Proof.conjLeft (Proof.conjRight done)
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft receipt))))
  have level := grade.eqTrans (Carrier.valueEq true)
  have ticket := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (fromContext rows deny)))
  exact .conjIntro done (.conjIntro (.conjLeft saved)
    (.conjIntro (replaceBound level.symmEq (.refl _) (withinSelf _))
    (.conjIntro (.conjLeft (.conjRight ticket)) (.conjIntro zero (.conjRight moves)))))

def rowsAt (old : Proof Δ (pendingAt k init rest decide scanner p i table pc x log w xs ctx cs shelf)) :
    Proof Δ (active k (compiled k init rest decide) (SourceBudget.input k p)
      i table log (size log) w ctx xs cs) :=
  .conjLeft (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjLeft old)))))))

def clash
    (old : Proof Δ (pendingAt k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (en : Proof Δ (TreeScan.enabled clashRule scanner x ctx))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x)))) .zero)) :
    Proof Δ (deliveredAt k init rest decide scanner p i table log ctx cs (TreeScan.argument x) shelf
      (branch pc x w ctx xs cs log shelf)) := by
  have hits := Proof.conjRight (clashElim en)
  exact run old (rowsAt old) (Links.memberBridge (.conjRight hits)) (Links.memberBridge (.conjLeft hits))
    zero (serviceCommand _ _ _ _ _ en zero)

def split
    (old : Proof Δ (pendingAt k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (en : Proof Δ (TreeScan.enabled splitRule scanner x ctx))
    (zero : Proof Δ (.eq (Join.leftAt x w xs ctx cs) .zero)) :
    let a := fst (TreeScan.argument x)
    let b := snd (TreeScan.argument x)
    Proof Δ (deliveredAt k init rest decide scanner p i table log (Join.context ctx a b)
      (Join.trees w ctx xs cs a b) (targetJoin a b) shelf (branch pc x w ctx xs cs log shelf)) := by
  let d := TreeScan.argument x
  let f := targetJoin (fst d) (snd d)
  have hits := Proof.conjRight (terminalElim en)
  have pairTree := Join.assemble (rowsAt old) (Links.memberBridge (Proof.conjLeft hits))
    (Links.memberBridge (Proof.conjLeft (Proof.conjRight hits)))
  have deny := memTail f (Links.memberBridge (Proof.conjRight (Proof.conjRight hits)))
  exact run old pairTree deny (memHead f ctx) zero (Join.service _ _ _ en zero)

def instantiate
    (old : Proof Δ (pendingAt k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (en : Proof Δ (TreeScan.enabled Inst.rule Replace.scanner x ctx))
    (zero : Proof Δ (.eq (Annotation.left (note (Thin.Instance.keyAt x w ctx xs cs))) .zero)) :
    let f := fst (TreeScan.argument x)
    Proof Δ (deliveredAt k init rest decide scanner p i table log (Thin.Instance.context ctx f)
      (Thin.Instance.trees x w ctx xs cs) (tagTerm 10 f) shelf (branch pc x w ctx xs cs log shelf)) := by
  let F := tagTerm 10 (fst (TreeScan.argument x))
  have diag := Reflexivity.checked (Proof.conjLeft (Proof.conjLeft old))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft old))))
  have result := Thin.Instance.instantiate (.conjIntro (rowsAt old) (.conjIntro (.conjLeft frame)
    (.conjIntro diag (.conjIntro (.conjLeft (.conjRight frame)) en))))
  exact run old (.conjRight result) (memTail F (.conjLeft result)) (memHead F ctx) zero
    (Thin.Instance.service _ _ _ en zero)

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
