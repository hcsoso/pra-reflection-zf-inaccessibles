import TimeTravelZF.BoundarySupplyHigherBirth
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

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)


def bundle (k : Nat) (N q p b log L w ctx xs cs : Term n) :=
  Formula.conj (Identity.state k p b) (.conj (Inputs.inRange p .zero)
    (.conj (.eq (size L) (size p)) (aligned N q (snapshot k p b) log L w ctx xs cs)))

def syncOf (old : Proof Δ (bundle k N q p b log L w ctx xs cs)) :
    Proof Δ (Ledger.Stay.synced L (snapshot k p b)) :=
  syncSaved (.conjLeft (.conjRight (.conjRight old))) (.conjLeft (.conjRight old))
    (.conjLeft (.conjLeft old))

def payBundle (old : Proof Δ (bundle k N q p b log L w ctx xs cs)) :
    Proof Δ (bundle k N q p (debit b) log L w ctx xs cs) :=
  .conjIntro (Prefix.Check.debitState (.conjLeft old)) (.conjIntro (.conjLeft (.conjRight old))
    (.conjIntro (.conjLeft (.conjRight (.conjRight old)))
      (payRows (syncOf old) (.conjRight (.conjRight (.conjRight old))))))

def bundleAt (ep : Proof Δ (.eq P p)) (eb : Proof Δ (.eq B b))
    (old : Proof Δ (bundle k N q p b log L w ctx xs cs)) :
    Proof Δ (bundle k N q P B log L w ctx xs cs) := by
  have len := mapOne Lists.size ep
  have info := Proof.conjRight old
  have rest := Proof.conjRight info
  exact .conjIntro (Identity.rewriteState ep eb (.conjLeft old))
    (.conjIntro (replaceBound len.symmEq (.refl _) (.conjLeft info))
    (.conjIntro ((Proof.conjLeft rest).eqTrans len.symmEq)
      (moveAligned (Paste.viewEq k ep eb) (.conjRight rest))))

def addBundle (c i f e h : Term n) (old : Proof Δ (bundle k N q p b log L w ctx xs cs)) :
    Proof Δ (bundle k N q (savedPage p b) (afterBirth k N p b c (tag i f e)) log
      (savedPage L h) w ctx xs cs) := by
  have rest := Proof.conjRight (Proof.conjRight old)
  have len := Target.appendSize (Δ := Δ) p b
  have lab := (Target.appendSize (Δ := Δ) L h).eqTrans (mapOne .succ (Proof.conjLeft rest))
  exact .conjIntro (Identity.append N c i f e (.conjLeft old))
    (.conjIntro (replaceBound len.symmEq (.refl _) (withinNext (.conjLeft (.conjRight old))))
    (.conjIntro (lab.eqTrans len.symmEq) (birthRows N c i f e h (syncOf old) (.conjRight rest))))

def bundleDraw (h : Term n) (step : Proof Δ (drawn k driver g i y j a e))
    (old : Proof Δ (bundle k (header g).budget q (here k driver g i).log
      (here k driver g i).board log L w ctx xs cs)) :
    let next := here k driver g (.unary .succ i)
    Proof Δ (bundle k (header g).budget q next.log next.board log (savedPage L h) w ctx xs cs) := by
  have eq := Proof.conjRight (.conjRight (.conjRight step))
  exact bundleAt (.conjLeft eq) (.conjRight eq) (addBundle .zero j a e h (payBundle old))

end Control
end Higher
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
