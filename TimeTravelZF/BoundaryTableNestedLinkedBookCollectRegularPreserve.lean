import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularBypass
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
namespace Refill
open Travel.Agreement (validAt)
open Reindex

def raw (k : Nat) (i : Term n) (ds : Proof Δ (.eq (fst b) (fst B))) :
    Proof Δ (.eq (.binary (Machine.ordinary k) b i) (.binary (Machine.ordinary k) B i)) := by
  refine casesOf (P := Internal.lower i (.numeral k)) (Q := upper i (.numeral k))
    (Internal.compare i (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower i (.numeral k) :: Δ) (Internal.lower i (.numeral k)) := assumeEq
    exact (Return.readEq b le).eqTrans ((mapTwo Lists.lookup (PRA.under _ ds) (.refl _)).eqTrans
      (Return.readEq B le).symmEq)
  · have lt : Proof (upper i (.numeral k) :: Δ) (slotBound k i) := PairRange.strictBound assumeEq
    exact (ordinaryNone b lt).eqTrans (ordinaryNone B lt).symmEq

def lengthEq (k : Nat) (p P : Term n) (ds : Proof Δ (.eq (fst b) (fst B))) :
    Proof Δ (.eq (Travel.Birth.count (snapshot k p b)) (Travel.Birth.count (snapshot k P B))) :=
  (Prefix.Check.countEq (archive k p) k b).eqTrans ((Permanent.widthEq _ _).eqTrans
    ((mapTwo .add (.refl _) (mapOne Lists.size ds)).eqTrans
      ((Permanent.widthEq _ _).symmEq.eqTrans (Prefix.Check.countEq (archive k P) k B).symmEq)))

def boundAt (P : Term n) (ds : Proof Δ (.eq (fst b) (fst B)))
    (pos : Proof Δ (validAt (Travel.Birth.count (snapshot k p b)) i)) :
    Proof Δ (validAt (Travel.Birth.count (snapshot k P B)) i) :=
  replaceBound (lengthEq k p P ds) (.refl _) pos

def rel (P : Term n) (ds : Proof Δ (.eq (fst b) (fst B)))
    (pos : Proof Δ (validAt (Travel.Birth.count (snapshot k p b)) i)) :
    Proof Δ (Ledger.related (snapshot k p b) i (snapshot k P B) i) := by
  have h := raw k i ds
  have e := (Prefix.Check.read (archive k p) (k := k) (b := b)
    (replaceBound (Prefix.Check.countEq (archive k p) k b) (.refl _) pos)).eqTrans
    ((mapThree .ifZero h (.refl (pair .one .zero)) (mapOne .rightCode (mapOne .pred h))).eqTrans
      (Prefix.Check.read (archive k P) (k := k) (b := B)
        (replaceBound (Prefix.Check.countEq (archive k P) k B) (.refl _) (boundAt P ds pos))).symmEq)
  exact .conjIntro (mapOne .leftCode e) (mapOne .leftCode (mapOne .rightCode e))

def block (P : Term n) (ds : Proof Δ (.eq (fst b) (fst B)))
    (h : Proof Δ (Ledger.Block.valid labels (snapshot k p b) a j)) :
    Proof Δ (Ledger.Block.valid labels (snapshot k P B) a j) := by
  let i := Inputs.witness Ledger.Block.test (.unary .succ j) (Ledger.Block.config labels (snapshot k P B) a)
  let A := Internal.lower (.unary .succ j) (.unary .succ i)
  have old := Ledger.Block.read (PRA.under A h) (TreeScan.Inst.strip (x := j) (y := i) assumeEq)
  exact Inputs.certify (.impIntro (Ledger.Block.give (.conjIntro (boundAt P (PRA.under A ds) (.conjLeft old))
    (Ledger.moveTag (rel P (PRA.under A ds) (.conjLeft old)) (.conjRight old)))))

def subject (P : Term n) (ds : Proof Δ (.eq (fst b) (fst B)))
    (h : Proof Δ (Subject.valid labels (snapshot k p b) i x j)) :
    Proof Δ (Subject.valid labels (snapshot k P B) i x j) := by
  have path := Proof.conjLeft h
  have pos := Proof.conjLeft (Proof.conjRight h)
  exact .conjIntro (.conjIntro (.conjLeft path) (.conjIntro (.conjLeft (.conjRight path))
    (block P ds (.conjRight (.conjRight path))))) (.conjIntro (boundAt P ds pos)
      (Ledger.transitive (Ledger.reverse (rel P ds pos)) (Ledger.transitive (.conjRight (.conjRight h))
        (rel P ds (Chain.topLive path)))))

def member (P : Term n) (ds : Proof Δ (.eq (fst b) (fst B)))
    (pos : Proof Δ (validAt (Travel.Birth.count (snapshot k p b)) j))
    (h : Proof Δ (Member.valid labels (snapshot k p b) i j x)) :
    Proof Δ (Member.valid labels (snapshot k P B) i j x) := by
  have e := rel P ds pos
  exact .conjIntro (moveEdge e (.conjLeft h))
    (Member.map (.conjLeft e) (mapTwo getDefault (.refl _) (.conjRight e))
      (.conjRight h) (fun p => .conjIntro (.conjLeft p) (subject P (PRA.under _ (PRA.under _ ds)) (.conjRight p))))

def preserve (P : Term n) (ds : Proof Δ (.eq (fst b) (fst B)))
    (gr : Proof Δ (.eq (parts b) (parts B)))
    (old : Proof Δ (membership labels (snapshot k p b) i j x)) :
    Proof Δ (membership labels (snapshot k P B) i j x) := by
  have edge := Proof.conjLeft old
  have pos := Proof.conjLeft (Proof.conjRight edge)
  have eq := (Prefix.Check.graphEq (Δ := Δ) (archive k P) k B).eqTrans
    (gr.symmEq.eqTrans (Prefix.Check.graphEq (archive k p) k b).symmEq)
  exact .conjIntro (.conjIntro (boundAt P ds (.conjLeft edge))
    (.conjIntro (boundAt P ds pos) (changeMem (mapOne .rightCode eq) (.conjRight (.conjRight edge)))))
    (member P ds pos (.conjRight old))

end Refill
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
