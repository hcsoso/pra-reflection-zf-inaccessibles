import TimeTravelZF.BoundaryTableNestedLinkedBookCollectSynthesisFire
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
open Seal.Regular (matrix points questionEq)
open Reindex

def membership (labels s u v m : Term n) :=
  Formula.conj (boundedEdge s u v) (Member.valid labels s u v m)

def literal {ρ : Program 2}
    (tree : Proof Δ (Parametric.valid ρ N p s log w (joinCode 1 i j) m c))
    (ok : Proof Δ (Head.guards labels s c))
    (left : Proof Δ (.eq (Facts.pt w i) u)) (right : Proof Δ (.eq (Facts.pt w j) v)) :
    Proof Δ (membership labels s u v m) := by
  have data := Head.read tree (Proof.conjLeft ok)
  have entry := Unary.readTree tree (Proof.conjRight ok)
  have L := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.leftField 1 i j)).eqTrans left
  have R := (mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (ProofTree.rightField 1 i j)).eqTrans right
  have root := Ledger.Physical.reindex L R (Proof.conjLeft data)
  have fact := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjLeft entry))) (headEq _ _)
  exact .conjIntro (.impElim (.conjLeft (.conjRight root)) (headEq _ _))
    (Facts.changeMember L R (.conjRight fact))

def overlap (labels s a y x : Term n) :=
  Formula.conj (membership labels s (lhs x) a (lhs (rhs x)))
    (membership labels s (lhs x) y (rhs (rhs x)))

def unpack {ρ : Program 2}
    (tree : Proof Δ (Parametric.valid ρ N p s log w (tagTerm 10 matrix) x c))
    (ok : Proof Δ (Head.guards labels s c))
    (reps : Proof Δ (.eq (Env.obj w) (TreeScan.push a (TreeScan.push y .zero)))) :
    Proof Δ (overlap labels s a y x) := by
  have body := Proof.conjRight (Proof.conjRight (Parametric.object tree))
  have kids := Proof.conjRight (Parametric.split body)
  have ph := Proof.impElim (.conjLeft (.conjRight (.conjRight (Head.read tree (.conjLeft ok))))) (headEq _ _)
  have tr := Proof.impElim (.conjLeft (.conjRight (.conjRight (Unary.readTree tree (.conjRight ok))))) (headEq _ _)
  have u := Proof.impElim (.conjLeft (.conjRight (Head.read body ph))) (headEq _ _)
  have v := Proof.impElim (.conjLeft (.conjRight (Unary.readTree body tr))) (headEq _ _)
  have eq := points (lhs x) reps
  exact .conjIntro
    (literal (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids))
      (.conjIntro (.conjLeft u) (.conjLeft v)) (.conjLeft eq) (.conjLeft (.conjRight eq)))
    (literal (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))
      (.conjIntro (.conjRight u) (.conjRight v)) (.conjLeft eq) (.conjRight (.conjRight eq)))

open Seal.Regular.Gate (firstRep secondRep)
open Shelf (liveTree)

def answer (k : Nat) (N labels args certs f : Term n) (dst : Row n) :=
  let t := note (selectedKey args certs f)
  let w := Annotation.frame t
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  overlap labels (snapshot k dst.log dst.board) (firstRep w) (secondRep w) x

variable {args certs origin : Term n}

def read (ok : Proof Δ (Returning.delivered k N table log bound labels args certs f dst))
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f))))) :
    Proof Δ (answer k N labels args certs f dst) := by
  let t := note (selectedKey args certs f)
  have eq := (Proof.conjLeft reg).eqTrans questionEq
  have reps := Proof.conjLeft (Env.unpack (Proof.conjLeft (Proof.conjRight reg)))
  have frame := (Proof.conjLeft (ProofTree.Context.branchEnv (Δ := Δ) (counter t) (Annotation.frame t))).eqTrans reps
  exact unpack (Parametric.relabel (.refl _) eq (.refl _) (.conjLeft ok)) (.conjRight ok) frame

def answerLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels w shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k rest) (update k fallback)
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let z := selectedKey args certs f
  Formula.imp (pending k init rest fallback scanner a i table log labels w shelf args certs f origin)
    (.imp (Transfer.Dest.regular (note z) (refAt (fst z))) (answer k (header g).budget labels args certs f dst))

def answerProof (a i table log labels w shelf args certs f origin : Term n) :
    Proof Δ (answerLaw k init rest fallback scanner a i table log labels w shelf args certs f origin) := by
  let P := pending k init rest fallback scanner a i table log labels w shelf args certs f origin
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have ok := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  exact .impIntro (.impIntro (read (PRA.under _ ok) (.logical (.premise .zero))))

def answerInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (answerLaw k init rest fallback scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact answerProof _ _ _ _ _ _ _ _ _ _ _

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
