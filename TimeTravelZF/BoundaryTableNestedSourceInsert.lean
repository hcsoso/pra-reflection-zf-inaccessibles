import TimeTravelZF.BoundaryTableNestedSourceEdges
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

open Separate

def firstArg (x : Term n) := fst (argument x)
def secondArg (x : Term n) := fst (snd (argument x))
def bodyArg (x : Term n) := snd (snd (argument x))

def keysAt (w ctx j l c : Term n) :=
  Formula.conj (fitsAt (.unary .succ (size (Env.obj w))) c)
    (.conj (mem ctx (tagTerm 3 l))
    (.conj (mem ctx (joinCode 2 j l))
      (mem ctx (Exit.neg (.unary TriggerKeys.insertKey (pair j (pair l c)))))))

def scan (en : Proof Δ (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx))
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w)))) :
    Proof Δ (keysAt w ctx (firstArg x) (secondArg x) (bodyArg x)) := by
  let z := argument x
  let a := Term.unary .leftCode z
  let t := Term.unary .rightCode z
  let b := Term.unary .leftCode t
  let c := Term.unary .rightCode t
  let ys : Fin 1 → Term n := Fin.cases z Fin.elim0
  have l : Proof (Δ) (.eq (.app .leftCode ys) a) := .refl _
  have r : Proof (Δ) (.eq (.app .rightCode ys) t) := .refl _
  have u := unaryComp .leftCode _ ys r
  have arg := (PairRange.allPairs (Δ := Δ) z).symmEq.eqTrans
    (mapTwo .pairCode (.refl a) (PairRange.allPairs t).symmEq)
  have info := Leaf.elim en
  have keys := Proof.conjRight info
  have roof := memberBridge (memTransport (.refl _) (fixedEq 3 u).symmEq (.conjLeft keys))
  have order := memberBridge (memTransport (.refl _) (Leaf.tag 2 l u).symmEq (.conjLeft (.conjRight keys)))
  have key : Proof (Δ) (.eq (.app TriggerKeys.insertKey ys)
      (.unary TriggerKeys.insertKey (pair a (pair b c)))) := mapOne TriggerKeys.insertKey arg
  have hit := memberBridge (memTransport (.refl _) (fixedEq 8 key).symmEq
    (.conjLeft (.conjRight (.conjRight keys))))
  have shape := (Proof.conjLeft info).eqTrans (Seal.Back.Ordinary.leafChange arg)
  have sc := WidthScan.insertPart (WidthScan.change shape (.refl _) width)
  exact .conjIntro sc (.conjIntro roof (.conjIntro order hit))

def indices (ok : Proof Δ (DiagonalRead.accepts (size (Env.obj w)) (joinCode 2 j l))) :
    Proof Δ (.conj (Inputs.inRange (Env.obj w) j) (Inputs.inRange (Env.obj w) l)) := by
  have h := DiagonalRead.read ok
  have e := pairElim (s := Joint.probe) (x := DiagonalRead.ones (size (Env.obj w)))
    (y := DiagonalRead.ones (size (Env.obj w))) (a := j) (b := l) (c := j) (d := l) 2 (by decide) h
  have eq := DiagonalRead.canonical (Δ := Δ) (Env.obj w)
  exact .conjIntro (Joint.present ((mapTwo getDefault eq (.refl j)).eqTrans
    (.conjLeft (Joint.forced (.conjLeft e)))))
    (Joint.present ((mapTwo getDefault eq (.refl l)).eqTrans
      (.conjLeft (Joint.forced (.conjRight e)))))

def recover (old : Proof Δ (Shelf.valid k N table src.log src.board log bound w ctx xs cs))
    (good : Proof Δ (Ledger.Physical.aligned (snapshot k src.log src.board) ctx xs cs))
    (book : Proof Δ (TreeCheck.aligned labels (snapshot k src.log src.board) ctx xs cs))
    (fit : Proof Δ (DiagonalRead.accepts (size (Env.obj w)) (joinCode 2 j l)))
    (keys : Proof Δ (keysAt w ctx j l c)) :
    Proof Δ (endpoints k src (pt w j) w j l) := by
  have both := indices fit
  have edge := order old good (.conjLeft (.conjRight (.conjRight keys)))
  have top := ceiling old book (.conjLeft (.conjRight keys))
  have high := roof (.conjLeft (.conjRight (unpackEdge edge))) top
  exact .conjIntro (.conjLeft both) (.conjIntro (.conjRight both)
    (.conjIntro (.refl _) (.conjIntro high edge)))

def allow (fund : Proof Δ (Ordinary.entry src.board h))
    (ends : Proof Δ (endpoints k src x w j l))
    (le : Proof Δ (Internal.lower (.numeral k) (level k src.board x))) :
    Proof Δ (History.Insertion.allowed k src x) := by
  have edge := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight ends)))
  have hx := Proof.conjLeft (unpackEdge edge)
  exact .conjIntro (Ordinary.live fund) (.conjIntro (Batch.chargedLive hx)
    (replaceBound (.refl _) (Frame.debitLevel hx).symmEq le))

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
