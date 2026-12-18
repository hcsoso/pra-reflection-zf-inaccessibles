import TimeTravelZF.BoundarySupplyReception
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

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}

namespace Route
open Travel.Agreement
open Cert.Vault.Correspondence (agreement)
open Travel.Agreement.ObjectWalk (pairElim)

/-- Decode the bank atom under its existential binder. The newly bound
element occupies slot zero, so the old set index is read one slot later. -/
def afterBinder (x m i : Term n) :
    Proof Δ (.eq (Env.get (TreeScan.push x m) (plus i .one)) (Env.get m i)) :=
  (mapTwo getDefault (.refl _) ((addSucc i .zero).eqTrans (mapOne .succ (addZero i)))).eqTrans
    (Env.next _ _ _)

def inTail (ok : Proof Δ (.eq (Env.get (ObjectWalk.Joint.mask (TreeScan.push x m))
    (plus r .one)) .one)) : Proof Δ (inRange m r) := by
  have eq := (mapTwo getDefault (ObjectWalk.Joint.maskPush (Δ := Δ) x m)
    (.refl (plus r .one))).eqTrans (afterBinder _ _ _)
  exact ObjectWalk.Joint.present (eq.symmEq.eqTrans ok)

def comparePoints (self : Proof Δ (agrees s x x))
    (live : Proof Δ (ObjectWalk.Joint.valid (Row.supply r d) (Row.supply a b) s m (Env.obj w))) :
    Proof Δ (.conj (inRange m r) (agrees s (Env.get m r) (Ledger.Facts.pt w a))) := by
  have body := ObjectWalk.Joint.enter live self
  have atom := Proof.conjLeft (ObjectWalk.Joint.both body)
  have pts := Proof.conjRight (pairElim 1 (by decide) (Proof.conjLeft atom))
  have scope := Proof.conjRight (pairElim 1 (by decide) (Proof.conjRight atom))
  exact .conjIntro (inTail (.conjLeft (ObjectWalk.Joint.forced scope)))
    (Occurrence.transport (afterBinder _ _ _) (afterBinder _ _ _) pts)

def changeSource (eq : Proof Δ (.eq f h))
    (old : Proof Δ (ObjectWalk.Joint.valid f g s m q)) :
    Proof Δ (ObjectWalk.Joint.valid h g s m q) := by
  have e := mapTwo .pairCode (mapTwo .pairCode eq.symmEq eq.symmEq) (Proof.refl (pair g g))
  exact .conjIntro ((mapTwo (paramCourse ObjectWalk.step) e (mapTwo .pairCode eq.symmEq (.refl _))).eqTrans (.conjLeft old))
    ((mapTwo (paramCourse ObjectWalk.step) e (mapTwo .pairCode eq.symmEq (.refl _))).eqTrans (.conjRight old))

def compareNumbers
    (shape : Proof Δ (.eq f (Row.supply r e)))
    (link : Proof Δ (agreement v w f (Row.supply a (val (num term)))))
    (numsEq : Proof Δ (.eq (Env.nums y) (Env.nums v))) :
    Proof Δ (.eq (Truth.value w term) (rowLevel y e)) := by
  have eq : Proof Δ (agreement y w (Row.supply r e)
      (Row.supply a (val (num term)))) :=
    (mapTwo (Library.Partial.Walk.run true) shape.symmEq numsEq).eqTrans link
  have body := arithmeticObject .zero .zero eq
  have row := Proof.conjRight (arithmeticPair body)
  have raw := Ledger.tailEqOf (Ledger.tailEqOf row)
  have lhs := Ledger.tailEqOf (Ledger.tailEqOf (mapTwo (Library.Partial.Walk.run true)
    (Proof.refl (joinCode 5 e (.zero : Term n))) (Proof.conjRight (Env.extendEq (Δ := Δ) false y .zero))))
  have rhs := (Ledger.Facts.closeRow (Δ := Δ) (Env.extended false w .zero) .zero term).eqTrans
    (Env.unchangedNumbers _ _ _)
  exact rhs.symmEq.eqTrans (raw.symmEq.eqTrans lhs)

def keySelf (ar : Term n) (link : Link Δ k N p b x z u j l A B c C D) :
    Proof Δ (agrees (paged ar k b) x x) := by
  have bound := Prefix.Check.live ar link.bound
  have hit := changeMem (mapOne .leftCode (Prefix.Check.graphEq ar k b)) link.selfLink
  exact .conjIntro bound (.conjIntro bound (.conjIntro hit hit))

def imageList (receiver : Term n) := Track.Batch.images (Cert.pointer receiver)

def selected (ok : Proof Δ (ObjectWalk.Mixed.ready s t (Env.obj v) (Env.obj v) m))
    (bound : Proof Δ (inRange m r)) :
    Proof Δ (Travel.slot (Travel.history (Annotation.keyData t)) (Ledger.Facts.pt v r) (Env.get m r)) := by
  have rows := Proof.conjRight (Proof.conjLeft ok)
  exact Rows.selected rows (replaceBound (Proof.conjLeft rows) (.refl _) bound)

end Route
end Paste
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
