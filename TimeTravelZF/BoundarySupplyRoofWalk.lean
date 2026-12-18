import TimeTravelZF.BoundarySupplyRoofAlignment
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

def changeTarget (eq : Proof Δ (.eq g h))
    (old : Proof Δ (ObjectWalk.Joint.valid f g s m q)) :
    Proof Δ (ObjectWalk.Joint.valid f h s m q) := by
  have e := mapTwo .pairCode (Proof.refl (pair f f)) (mapTwo .pairCode eq.symmEq eq.symmEq)
  exact .conjIntro ((mapTwo (paramCourse ObjectWalk.step) e (.refl _)).eqTrans (.conjLeft old))
    ((mapTwo (paramCourse ObjectWalk.step) e (.refl _)).eqTrans (.conjRight old))

def pointMatch (s m w r a : Term n) :=
  Formula.conj (Inputs.inRange m r) (agrees s (Env.get m r) (pt w a))

def freePoint (x : Term n)
    (same : Proof Δ (agrees s (Env.get (TreeScan.push x m) (.unary .succ r))
      (Env.get (TreeScan.push x (Env.obj w)) (.unary .succ a))))
    (scope : Proof Δ (.eq (Env.get (ObjectWalk.Joint.mask (TreeScan.push x m))
      (.unary .succ r)) .one)) :
    Proof Δ (pointMatch s m w r a) := by
  have mask := ObjectWalk.Joint.maskPush (Δ := Δ) x m
  have e := (mapTwo getDefault mask (.refl (.unary .succ r))).eqTrans (Env.next _ _ _)
  exact .conjIntro (ObjectWalk.Joint.present (e.symmEq.eqTrans scope))
    (Occurrence.transport (Env.next _ _ _) (Env.next _ _ _) same)

def bothPoints (self : Proof Δ (agrees s x x))
    (ok : Proof Δ (ObjectWalk.Joint.valid (formulaAt α₀ υ₀) (formulaAt α υ) s m (Env.obj w))) :
    Proof Δ (.conj (pointMatch s m w (.numeral α₀) (.numeral α))
      (pointMatch s m w (.numeral υ₀) (.numeral υ))) := by
  have src := Paste.Route.changeSource (mapTwo .nodeCode (.refl (.numeral 10)) (bodyCode α₀ υ₀)) ok
  have dst := changeTarget (mapTwo .nodeCode (.refl (.numeral 10)) (bodyCode α υ)) src
  have split := ObjectWalk.Joint.both (ObjectWalk.Joint.enter dst self)
  have hi := Proof.conjLeft split
  have lo := Proof.conjRight (ObjectWalk.Joint.both (.conjRight split))
  have top := Proof.conjRight (pairElim 2 (by decide) (Proof.conjLeft hi))
  have bot := Proof.conjLeft (pairElim 2 (by decide) (Proof.conjLeft lo))
  have upper := Proof.conjRight (pairElim 2 (by decide) (Proof.conjRight hi))
  have lower := Proof.conjLeft (pairElim 2 (by decide) (Proof.conjRight lo))
  exact .conjIntro (freePoint x bot (.conjLeft (ObjectWalk.Joint.forced lower)))
    (freePoint x top (.conjLeft (ObjectWalk.Joint.forced upper)))

end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
