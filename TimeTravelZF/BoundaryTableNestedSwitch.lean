import TimeTravelZF.BoundaryTableNestedIssue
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

def testTag (j : Nat) : Program 3 :=
  Test.term (Commute.delta (fst (snd (.var 1))) (.numeral j))

def switchAt (j : Nat) (yes no : Program 3) :=
  Program.ifZero.apply₃ (testTag j) yes no

theorem substNum (j : Nat) (σ : Fin 3 → Term n) :
    (Term.numeral j).subst σ = Term.numeral j := by
  induction j with
  | zero => exact Term.subst_zero σ
  | succ j ih => simp only [Term.numeral,Term.subst_unary,ih]

def readTag (j : Nat) (yes no : Program 3) (i v g q : Term n) :
    Proof Δ (.eq (.ternary (switchAt j yes no) i (pair v q) g)
      (Path.pick (Commute.delta (fst q) (.numeral j))
        (.ternary yes i (pair v q) g) (.ternary no i (pair v q) g))) := by
  let σ := TreeScan.input i (pair v q) g
  have test := Test.termEq (Δ := Δ) σ (Commute.delta (fst (snd (.var 1))) (.numeral j))
  simp only [Commute.delta,fst,snd,Term.subst_binary,Term.subst_unary,substNum,Term.subst] at test
  have eq := mapOne .leftCode (pairFields.right v q : Proof Δ (.eq (snd (pair v q)) q))
  exact ternaryComp .ifZero (testTag j) _ _ σ (test.eqTrans
    (mapTwo .add (mapTwo .sub eq (.refl _)) (mapTwo .sub (.refl _) eq))) (.refl _) (.refl _)

def tagged (j : Nat) (x : Term n) := pair (.unary .succ (.numeral j)) x

def hit (j : Nat) (yes no : Program 3) (i v g x : Term n) :
    let z := pair v (tagged j x)
    Proof Δ (.eq (.ternary (switchAt (j+1) yes no) i z g) (.ternary yes i z g)) :=
  (readTag _ _ _ _ _ _ _).eqTrans (Path.yes (pairFields.left _ _) _ _)

def skip {j a : Nat} (ne : j+1 ≠ a) (yes no : Program 3) (i v g x : Term n) :
    let z := pair v (tagged j x)
    Proof Δ (.eq (.ternary (switchAt a yes no) i z g) (.ternary no i z g)) := by
  have eq : Proof Δ (.eq (fst (tagged j x)) (.numeral (j+1))) := pairFields.left _ _
  have miss : Proof Δ (Formula.eq (fst (tagged j x)) (.numeral a)).neg :=
    .impIntro (.impElim (Anchor.distinct _ _ ne) ((PRA.under _ eq).symmEq.eqTrans assumeEq))
  exact (readTag _ _ _ _ _ _ _).eqTrans (Path.no miss _ _)

def nextTag (j : Nat) : Program 3 :=
  Program.pairCode.apply₂ (constNat 3 (j+2))
    (Program.pairCode.apply₂ (Program.leftCode.apply₁ (.proj 1))
      (Program.rightCode.apply₁ (Program.rightCode.apply₁ (.proj 1))))

def nextEq (j : Nat) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (nextTag j) i (pair v (tagged j x)) g)
      (tagged (j+1) (pair v x))) := by
  let σ := TreeScan.input i (pair v (tagged j x)) g
  have id : Proof Δ (.eq (.app (.proj 1) σ) (pair v (tagged j x))) := .equation (.proj 1 σ)
  have cmd := (unaryComp .rightCode _ σ id).eqTrans (pairFields.right _ _)
  exact binaryComp .pairCode _ _ σ (numeralEquation _ _)
    (binaryComp .pairCode _ _ σ ((unaryComp .leftCode _ σ id).eqTrans (pairFields.left _ _))
      ((unaryComp .rightCode _ σ cmd).eqTrans (pairFields.right _ _)))

def commands (rest : Program 3) :=
  switchAt 5 Ordinary.tick (switchAt 6 pairCommand rest)

def updates (decide : Program 3) :=
  switchAt 5 (nextTag 4) (switchAt 6 (nextTag 5) decide)

def first (e : Bool) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Carrier.choose e k (commands rest)) i (pair v (tagged 4 x)) g)
      (askDraw (Permanent.roof .zero))) :=
  (skip (j := 4) (a := 3) (by decide) (Carrier.issue e k) (commands rest) i v g x).eqTrans
    ((hit 4 _ _ _ _ _ _).eqTrans (Ordinary.tickEq _ _ _))

def second (e : Bool) (k : Nat) (rest : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Carrier.choose e k (commands rest)) i (pair v (tagged 5 x)) g)
      (askPair .zero)) :=
  (skip (j := 5) (a := 3) (by decide) (Carrier.issue e k) (commands rest) i v g x).eqTrans
    ((skip (j := 5) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
      ((hit 5 _ _ _ _ _ _).eqTrans (pairEq _ _ _)))

def advanceFirst (k : Nat) (decide : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Control.dispatch true k (updates decide)) i (pair v (tagged 4 x)) g)
      (tagged 5 (pair v x))) :=
  (skip (j := 4) (a := 3) (by decide) (Control.execute true k) (updates decide) i v g x).eqTrans
    ((hit 4 _ _ _ _ _ _).eqTrans (nextEq 4 _ _ _ _))

def advanceSecond (k : Nat) (decide : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Control.dispatch true k (updates decide)) i (pair v (tagged 5 x)) g)
      (tagged 6 (pair v x))) :=
  (skip (j := 5) (a := 3) (by decide) (Control.execute true k) (updates decide) i v g x).eqTrans
    ((skip (j := 5) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
      ((hit 5 _ _ _ _ _ _).eqTrans (nextEq 5 _ _ _ _)))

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
