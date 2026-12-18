import TimeTravelZF.BoundaryTableNestedCompose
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

def relation (s y w g f : Term n) :=
  Formula.conj (compatible g f) (.conj (agreement y w g f) (Joint.valid g f s (Env.obj y) (Env.obj w)))

def switchBoard (eq : Proof Δ (.eq s t)) (old : Proof Δ (Joint.valid f g s x y)) :
    Proof Δ (Joint.valid f g t x y) :=
  .conjIntro ((mapTwo (paramCourse ObjectWalk.step) (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode eq.symmEq (.refl _)))).eqTrans (.conjLeft old))
    (.conjRight old)

def closedAt (eq : Proof Δ (.eq t s)) (old : Proof Δ (boardClosed s)) :
    Proof Δ (boardClosed t) := by
  have len := mapOne Lists.size (mapOne .leftCode (mapOne .rightCode eq))
  have diag := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))
  exact .conjIntro (Ledger.Floyd.transport len (mapOne .leftCode diag) (.conjLeft old))
    (Ledger.Floyd.transport len (mapOne .rightCode diag) (.conjRight old))

def matchAfter (eq : Proof Δ (.eq s (snapshot k p (Merge.output k v b (Travel.fields a d pivot j z)))))
    (old : Proof Δ (ByTable.caller N table (snapshot k p b) log f x t r w m g y (Env.obj y)))
    (rows : Proof Δ (Rows.done s (Env.obj w) (Env.obj w) (translated k v m))) :
    Proof Δ (.conj (boardClosed s) (relation s (Right.moved k v y) w g f)) := by
  have closed := closedAt eq (Proof.conjLeft (Paste.physical k (archive k p) v b (Travel.fields a d pivot j z)))
  have cmp := Proof.conjRight old
  have e := Proof.conjRight (Right.projections (Δ := Δ) k v y)
  have arith := (Cert.Vault.Frozen.codeEq e (Proof.refl g)).eqTrans
    (Proof.conjLeft (Proof.conjRight cmp)).symmEq
  have carried := Right.moveReceiver v a d pivot j z (Proof.conjRight (Proof.conjRight cmp))
  have joint := restoreRows closed rows (switchBoard eq.symmEq carried)
  exact .conjIntro closed (.conjIntro (Signature.reverse (.conjLeft cmp))
    (.conjIntro arith (Reverse.flipValid joint)))

def matchOwners (eq : Proof Δ (.eq s (snapshot k p (Merge.output k v b (Travel.fields a d pivot j z)))))
    (old : Proof Δ (ByTable.caller N table (snapshot k p b) log f x t r w m g y (Env.obj y)))
    (left : Proof Δ (ProofTree.Context.equalEnv u y))
    (right : Proof Δ (ProofTree.Context.equalEnv u h))
    (rows : Proof Δ (Rows.done s (Env.obj w) (Env.obj w) (translated k v m))) :
    Proof Δ (.conj (boardClosed s) (relation s (Right.moved k v h) w g f)) :=
  matchAfter eq (ByTable.callerEnv
    (.conjIntro ((Proof.conjLeft right).symmEq.eqTrans (.conjLeft left))
      ((Proof.conjRight right).symmEq.eqTrans (.conjRight left))) old) rows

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
