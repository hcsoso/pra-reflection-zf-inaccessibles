import TimeTravelZF.BoundaryTableNestedMatch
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
namespace Restore
open ObjectWalk
open Ledger.Floyd (boardClosed)
open Track.Batch (changeRight)
open Cert.Vault.Correspondence (agreement)

def tagEq (rel : Proof Δ (relation s y w g f)) :
    Proof Δ (.eq (hd g) (hd f)) :=
  .conjLeft (Links.weak (.conjLeft rel))

def rewriteJoint (a : Proof Δ (.eq g d)) (b : Proof Δ (.eq f h))
    (old : Proof Δ (Joint.valid g f s x m)) :
    Proof Δ (Joint.valid d h s x m) :=
  Reverse.flipValid (changeRight a (Reverse.flipValid (changeRight b old)))

def atDenial (rel : Proof Δ (relation s y w g f)) (tag : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (Joint.valid (tl g) (tl f) s (Env.obj y) (Env.obj w)) :=
  Joint.neg (rewriteJoint (Archive.tagShape ((tagEq rel).eqTrans tag)) (Archive.tagShape tag)
    (.conjRight (.conjRight rel)))

def retargetCaller (closed : Proof Δ (boardClosed s))
    (rel : Proof Δ (relation s y v g f)) (tag : Proof Δ (.eq (hd f) (.numeral 8)))
    (old : Proof Δ (ByTable.caller N table s log h x t r w m (tl g) y (Env.obj y))) :
    Proof Δ (ByTable.caller N table s log h x t r w m (tl f) v (Env.obj v)) := by
  have walk := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  exact TableLift.changeBody (.conjLeft rel) (.conjLeft (.conjRight rel)) tag old
    (compose closed walk (Reverse.flipValid (atDenial rel tag)))

def row (closed : Proof Δ (boardClosed s)) (rel : Proof Δ (relation s y v g f))
    (old : Proof Δ (Inputs.row (Nested.test k)
      (Nested.config N table p b s log bound y (Env.obj y)) g x z)) :
    Proof Δ (Inputs.row (Nested.test k) (Nested.config N table p b s log bound v (Env.obj v)) f x z) := by
  let P := Formula.eq (hd f) (.numeral 8)
  have tag : Proof (P :: Δ) P := assumeEq
  have src := Nested.take (PRA.under P old)
  have before := (PRA.under P (tagEq rel)).eqTrans tag
  have caller := Proof.impElim (ByTable.take (Proof.conjLeft src)) before
  exact Nested.give (.conjIntro (ByTable.give (.impIntro
    (retargetCaller (PRA.under P closed) (PRA.under P rel) tag caller)))
      (.impIntro (.impElim (.conjRight src) before)))

open Shelf (selectedKey trip)
def matched (k : Nat) (driver : Program 3) (g i ctx cs f : Term n) :=
  let z := selectedKey ctx cs f
  let w := Annotation.frame (Shelf.note z)
  let y := ProofTree.Context.owner (Inputs.pick ctx cs f)
  let dst := here k driver g (.unary .succ i)
  let s := snapshot k dst.log dst.board
  Formula.conj (boardClosed s) (relation s (Right.moved k (Shelf.saved z) y) w f (Shelf.source z))

def atClash (old : Proof Δ (Shelf.active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) (hit : Proof Δ (mem ctx f))
    (done : Proof Δ (Shelf.result k driver g i table (selectedKey ctx cs f))) :
    Proof Δ (matched k driver g i ctx cs f) := by
  have neg := Shelf.fromContext old deny
  have arg := Shelf.select old hit
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft done))
  have data := Proof.conjRight (Proof.conjRight (Proof.conjLeft receipt))
  have board := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  have eq := Paste.viewEq k (Proof.conjLeft data) board
  exact matchOwners eq (.conjLeft (.conjRight neg)) (.conjLeft neg) (.conjRight arg) (.conjRight done)

end Restore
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
