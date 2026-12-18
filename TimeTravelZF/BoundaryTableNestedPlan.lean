import TimeTravelZF.BoundaryTableNestedSchedule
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

def arrange (k : Nat) (g q : Term n) :=
  Path.pick (Commute.delta (fst q) (.numeral 7))
    (.unary selectCode (.binary (program k) g q))
    (Path.pick (Commute.delta (fst q) (.numeral 4)) (.unary selectCode q) q)

def route (k : Nat) : Program 2 := Test.term (arrange k (.var 0) (.var 1))

def routeEq (k : Nat) (g q : Term n) :
    Proof Δ (.eq (.binary (route k) g q) (arrange k g q)) := by
  have e := Test.termEq (Δ := Δ) (Path.binaryArgs g q) (arrange k (.var 0) (.var 1))
  simp only [arrange,Path.pick,Commute.delta,fst,Term.numeral,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at e
  exact e

def different {j a : Nat} (h : j+1 ≠ a) (x : Term n) :
    Proof Δ (Formula.eq (fst (tagged j x)) (.numeral a)).neg :=
  .impIntro (.impElim (Anchor.distinct _ _ h) ((pairFields.left _ _).symmEq.eqTrans assumeEq))

def mid (k : Nat) (g x : Term n) :
    Proof Δ (.eq (.binary (route k) g (tagged 5 x)) (tagged 5 x)) :=
  (routeEq _ _ _).eqTrans ((Path.no (different (j := 5) (a := 7) (by decide) x) _ _).eqTrans
    (Path.no (different (j := 5) (a := 4) (by decide) x) _ _))

def restored (k : Nat) (g x : Term n) :
    Proof Δ (.eq (.binary (route k) g (tagged 3 x)) (.unary selectCode (tagged 3 x))) :=
  (routeEq _ _ _).eqTrans ((Path.no (different (j := 3) (a := 7) (by decide) x) _ _).eqTrans
    (Path.yes (pairFields.left _ _) _ _))

def completed (k : Nat) (g x : Term n) :
    Proof Δ (.eq (.binary (route k) g (tagged 6 x))
      (.unary selectCode (.binary (program k) g (tagged 6 x)))) :=
  (routeEq _ _ _).eqTrans (Path.yes (pairFields.left _ _) _ _)

def action (k : Nat) (rest : Program 3) := Carrier.choose true k (commands rest)

def update (k : Nat) (decide : Program 3) :=
  (route k).apply₂ (.proj 2) (Control.dispatch true k (updates decide))

def plan (k : Nat) (rest decide : Program 3) := afterCode k (action k rest) (update k decide)

def driverCode (k : Nat) (init : Program 1) (rest decide : Program 3) :=
  driverFor k init (plan k rest decide) (action k rest)

def queue (k : Nat) (init : Program 1) (rest decide : Program 3) (g i : Term n) :=
  pending k init (plan k rest decide) (action k rest) g i

def updateEq (k : Nat) (decide : Program 3) (i v g : Term n) :
    Proof Δ (.eq (.ternary (update k decide) i v g)
      (.binary (route k) g (.ternary (Control.dispatch true k (updates decide)) i v g))) := by
  let σ := TreeScan.input i v g
  exact binaryComp (route k) (.proj 2) _ σ (.equation (.proj 2 σ)) (.refl _)

def move {j : Nat} (q : Proof Δ (.eq (queue k init rest decide g i) (tagged j x))) :
    let driver := driverCode k init rest decide
    let v := regs k driver g i
    let next := regs k driver g (.unary .succ i)
    Proof Δ (.eq (queue k init rest decide g (.unary .succ i))
      (.binary (route k) g (.ternary (Control.dispatch true k (updates decide))
        (pair i v) (pair next (tagged j x)) g))) :=
  (post q).eqTrans (updateEq _ _ _ _ _)

def cutTrace (q : Proof Δ (.eq (queue k init rest decide g i) (tagged 4 x))) :
    let driver := driverCode k init rest decide
    let v := regs k driver g (.unary .succ i)
    let last := regs k driver g (.unary .succ (.unary .succ i))
    Proof Δ (.conj (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
      (.conj (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
        (.eq (queue k init rest decide g (.unary .succ (.unary .succ i)))
          (.unary selectCode (.binary (program k) g (tagged 6 (pair last (pair v x)))))))) := by
  have half := (move q).eqTrans ((mapTwo (route k) (.refl _) (advanceFirst _ _ _ _ _ _)).eqTrans
    (mid _ _ _))
  exact .conjIntro ((runOutside q).eqTrans (first _ _ _ _ _ _ _))
    (.conjIntro ((runOutside half).eqTrans (second _ _ _ _ _ _ _))
    ((move half).eqTrans ((mapTwo (route k) (.refl _) (advanceSecond _ _ _ _ _ _)).eqTrans
      (completed _ _ _))))

def clashTrace (q : Proof Δ (.eq (queue k init rest decide g i) (Control.callState ctx cs f log shelf))) :
    let driver := driverCode k init rest decide
    Proof Δ (.conj (.eq (inputAt k driver g i)
      (request (note (selectedKey ctx cs f)) (Carrier.formula true)))
      (.eq (queue k init rest decide g (.unary .succ i))
        (.unary selectCode (Control.resumeState k g ctx cs f log shelf)))) :=
  .conjIntro ((runOutside q).eqTrans (Carrier.branchEq true k (commands rest) _ _ _ _ _ _ _ _))
    ((move (j := 2) q).eqTrans ((mapTwo (route k) (.refl _)
      (Control.selected true k (updates decide) _ _ _ _ _ _ _ _)).eqTrans (restored _ _ _)))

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
