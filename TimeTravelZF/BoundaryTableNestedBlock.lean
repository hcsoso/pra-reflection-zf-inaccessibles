import TimeTravelZF.BoundaryTableNestedTicket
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

namespace Controller
variable {emit : Program 3}

namespace Block
def firstTicket : Program 3 :=
  Program.pairCode.apply₂ (constNat 3 1)
    (Program.leftCode.apply₁ (Program.rightCode.apply₁ queuePart))

def roofTicket : Program 3 :=
  Batch.Mixed.pairCodeAt.apply₃ (.proj 0) regPart (.proj 2)

def target : Program 3 :=
  let R := fun x : Program 3 => Program.rightCode.apply₁ x
  Program.leftCode.apply₁ (R (R (R (R (R queuePart)))))

def tickets (k : Nat) (rest : Program 3) :=
  switchAt 11 firstTicket (switchAt 12 roofTicket (switchAt 13 roofTicket
    (switchAt 14 (liftCommand k target) rest)))

/-- Feed the return packet to the continuation before issuing the next ticket. -/
def finish (decide : Program 3) : Program 3 :=
  decide.apply₃ (.proj 0) (Program.pairCode.apply₂ regPart (nextTag 13)) (.proj 2)

def updatesAt (decide : Program 3) :=
  switchAt 11 (nextTag 10) (switchAt 12 (nextTag 11) (switchAt 13 (nextTag 12)
    (switchAt 14 (finish decide) decide)))

def firstEq (i v g x y : Term n) :
    Proof Δ (.eq (.ternary firstTicket i (pair v (tagged 10 (pair x y))) g)
      (Batch.Mixed.requestInsert x)) := by
  let ys := Generate.triple i (pair v (tagged 10 (pair x y))) g
  have q := queueEq (Δ := Δ) i g (.refl (pair v (tagged 10 (pair x y))))
  exact binaryComp .pairCode _ _ ys (numeralEquation _ _)
    ((unaryComp .leftCode _ ys
      ((unaryComp .rightCode queuePart ys q).eqTrans (pairFields.right _ _))).eqTrans (pairFields.left _ _))

def roofEq (i v g x : Term n) :
    Proof Δ (.eq (.ternary roofTicket i (pair v x) g)
      (Batch.Mixed.original (Command.issuePair (Generate.decode v).board .zero))) := by
  let ys := Generate.triple i (pair v x) g
  exact (ternaryComp Batch.Mixed.pairCodeAt (.proj 0) regPart (.proj 2) ys
    (.equation (.proj 0 ys)) (regEq i g (.refl _)) (.equation (.proj 2 ys))).eqTrans
    (Batch.Mixed.pairCodeAtEq _ _ _)

def targetEq (i v g a b c x t y : Term n) :
    Proof Δ (.eq (.ternary target i (pair v (tagged 13 (pair a (pair b (pair c (pair x (pair t y))))))) g)
      t) := by
  let u := pair v (tagged 13 (pair a (pair b (pair c (pair x (pair t y))))))
  let ys := Generate.triple i u g
  have q := queueEq (Δ := Δ) i g (Proof.refl u)
  have e := (unaryComp .rightCode queuePart ys q).eqTrans (pairFields.right _ _)
  have f := (unaryComp .rightCode _ ys e).eqTrans (pairFields.right _ _)
  have h := (unaryComp .rightCode _ ys f).eqTrans (pairFields.right _ _)
  have l := (unaryComp .rightCode _ ys h).eqTrans (pairFields.right _ _)
  have m := (unaryComp .rightCode _ ys l).eqTrans (pairFields.right _ _)
  exact (unaryComp .leftCode _ ys m).eqTrans (pairFields.left _ _)

def on10 (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (tickets k rest) i (pair v (tagged 10 x)) g)
      (.ternary firstTicket i (pair v (tagged 10 x)) g)) :=
  hit 10 _ _ _ _ _ _

def go10 (decide : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (updatesAt decide) i (pair v (tagged 10 x)) g)
      (tagged 11 (pair v x))) :=
  (hit 10 _ _ _ _ _ _).eqTrans (Dispatch.nextEq 10 _ _ _ _)

def on11 (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (tickets k rest) i (pair v (tagged 11 x)) g)
      (.ternary roofTicket i (pair v (tagged 11 x)) g)) :=
  (Dispatch.skip (j := 11) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    (hit 11 _ _ _ _ _ _)

def go11 (decide : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (updatesAt decide) i (pair v (tagged 11 x)) g)
      (tagged 12 (pair v x))) :=
  (Dispatch.skip (j := 11) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 11 _ _ _ _ _ _).eqTrans (Dispatch.nextEq 11 _ _ _ _))

def on12 (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (tickets k rest) i (pair v (tagged 12 x)) g)
      (.ternary roofTicket i (pair v (tagged 12 x)) g)) :=
  (Dispatch.skip (j := 12) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 12) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    (hit 12 _ _ _ _ _ _))

def go12 (decide : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (updatesAt decide) i (pair v (tagged 12 x)) g)
      (tagged 13 (pair v x))) :=
  (Dispatch.skip (j := 12) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 12) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 12 _ _ _ _ _ _).eqTrans (Dispatch.nextEq 12 _ _ _ _)))

def on13 (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (tickets k rest) i (pair v (tagged 13 x)) g)
      (.ternary (liftCommand k target) i (pair v (tagged 13 x)) g)) :=
  (Dispatch.skip (j := 13) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 13) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 13) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    (hit 13 _ _ _ _ _ _)))

def finishEq (decide : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (finish decide) i (pair v (tagged 13 x)) g)
      (.ternary decide i (pair v (tagged 14 (pair v x))) g)) := by
  let σ := Generate.triple i (pair v (tagged 13 x)) g
  exact ternaryComp decide (.proj 0) _ (.proj 2) σ (.equation (.proj 0 σ))
    (binaryComp .pairCode regPart (nextTag 13) σ (regEq i g (.refl _))
      (Dispatch.nextEq 13 _ _ _ _)) (.equation (.proj 2 σ))

def go13 (decide : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (updatesAt decide) i (pair v (tagged 13 x)) g)
      (.ternary decide i (pair v (tagged 14 (pair v x))) g)) :=
  (Dispatch.skip (j := 13) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 13) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 13) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 13 _ _ _ _ _ _).eqTrans (finishEq _ _ _ _ _))))


end Block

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
