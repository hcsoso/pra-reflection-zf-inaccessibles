import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularScope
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
namespace Regular
namespace Initial
variable {other alternate : Program 3} {next : Term n}
open Library.Encode (presentAt)
open Aux (containsAt_iff)

def quoted {J I o m : Nat}
    (ok : (Aux.Tree.regular J I).check o m Γ = true)
    (old : Proof Δ (live k init (emitAt k (send k other rest)) (update k (respond k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (deep : Proof Δ (ArithmeticReturn.checks log shelf ctx xs cs))
    (eq : Proof Δ (.eq x (code ⟨.regular J I,o,m,Γ⟩))) :
    Proof Δ (result k init (send k other rest) (respond k alternate fallback)
      scanner a i table log labels w shelf ctx xs cs (.numeral J) (.numeral I)
      (Decode.branch pc x w ctx xs cs log shelf)) := by
  have liveSite := Proof.conjLeft (Proof.conjRight (Proof.conjLeft old))
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight liveSite))
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  have same : Proof Δ (.eq (val (Source.Quote.contextP Γ)) ctx) :=
    ((TreeScan.ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans
      (Proof.conjLeft (TreeScan.recover checked))
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have ei := numeralEquation (Δ := Δ) Library.Encode.args J
  have ea := numeralEquation (Δ := Δ) Library.Encode.args I
  have shape := Library.Encode.cell 0 (Library.Encode.tag 20 (Library.Encode.join ei ea))
    same Library.Encode.zero Library.Encode.zero
  have hit := Links.memberBridge (presentAt same ok.1.2 (Library.Encode.tag 1 (Library.Encode.join ei ea)))
  have no := Links.memberBridge (presentAt same ok.2 (Library.Encode.tag 8 (Seal.Regular.targetEq I)))
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft old)))
  have range := rangeOfDenial (Join.align rows no)
  exact fire I old deep (eq.eqTrans shape) range hit no

def quotedLaw (J I o m k : Nat) (Γ : Aux.Ctx) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init (emitAt k (send k other rest)) (update k (respond k alternate fallback))
    scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (ArithmeticReturn.checks log shelf ctx xs cs)
    (.imp (.eq x (code ⟨.regular J I,o,m,Γ⟩))
      (result k init (send k other rest) (respond k alternate fallback)
        scanner a i table log labels w shelf ctx xs cs (.numeral J) (.numeral I)
          (Decode.branch pc x w ctx xs cs log shelf))))

def quotedProof {J I o m : Nat} (ok : (Aux.Tree.regular J I).check o m Γ = true)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (quotedLaw J I o m k Γ init other rest alternate fallback scanner a i table pc x log labels w shelf ctx xs cs next) :=
  .impIntro (.impIntro (.impIntro (quoted ok (next := next) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) assumeEq)))

def quotedInPRA (J I o m k : Nat) (Γ : Aux.Ctx) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (ok : (Aux.Tree.regular J I).check o m Γ = true) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (quotedLaw J I o m k Γ init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact quotedProof ok _ _ _ _ _ _ _ _ _ _ _ _ _

end Initial
end Regular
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
