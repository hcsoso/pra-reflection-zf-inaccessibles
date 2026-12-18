import TimeTravelZF.BoundaryTableNestedServiceTrip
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

namespace Transfer

def issue (k : Nat) : Program 3 :=
  let q : Program 3 := Program.rightCode.apply₁ (.proj 1)
  let call := Program.leftCode.apply₁ (Program.rightCode.apply₁ q)
  (Carrier.issue true k).apply₃ (.proj 0) (Program.pairCode.apply₂ (Program.leftCode.apply₁ (.proj 1)) call) (.proj 2)

def send (k : Nat) (rest : Program 3) := Thin.send (switchAt 9 (issue k) rest)
def updateAt (decide : Program 3) := Thin.advance (switchAt 9 (nextTag 8) decide)

def issueEq (k : Nat) (i v g ctx cs f log shelf x : Term n) :
    let z := Control.callState ctx cs f log shelf
    Proof Δ (.eq (.ternary (issue k) i (pair v (waiting z x)) g)
      (request (note (selectedKey ctx cs f)) (Carrier.formula true))) := by
  let z := Control.callState ctx cs f log shelf
  let σ := TreeScan.input i (pair v (waiting z x)) g
  have id : Proof Δ (.eq (.app (.proj 1) σ) (pair v (waiting z x))) := .equation (.proj 1 σ)
  have cmd := (unaryComp .rightCode _ σ id).eqTrans (pairFields.right _ _)
  have body := (unaryComp .rightCode _ σ cmd).eqTrans (pairFields.right _ _)
  have left := (unaryComp .leftCode _ σ body).eqTrans (pairFields.left _ _)
  have head := (unaryComp .leftCode _ σ id).eqTrans (pairFields.left _ _)
  exact (ternaryComp (Carrier.issue true k) (.proj 0) _ (.proj 2) σ (.equation (.proj 0 σ))
    (binaryComp .pairCode _ _ σ head left) (.equation (.proj 2 σ))).eqTrans
      (Carrier.issueEq true _ _ _ _ _ _ _ _ _)

def execute (k : Nat) (rest : Program 3) (i v g ctx cs f log shelf x : Term n) :
    let z := Control.callState ctx cs f log shelf
    Proof Δ (.eq (.ternary (action k (send k rest)) i (pair v (waiting z x)) g)
      (request (note (selectedKey ctx cs f)) (Carrier.formula true))) :=
  (skip (j := 8) (a := 3) (by decide) (Carrier.issue true k) (commands (send k rest)) i v g _).eqTrans
    ((skip (j := 8) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((skip (j := 8) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((skip (j := 8) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 8 _ _ _ _ _ _).eqTrans (issueEq _ _ _ _ _ _ _ _ _ _)))))

def forward (k : Nat) (decide : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Control.dispatch true k (updates (updateAt decide))) i
      (pair v (tagged 8 x)) g) (tagged 9 (pair v x))) :=
  (skip (j := 8) (a := 3) (by decide) (Control.execute true k) (updates (updateAt decide)) i v g x).eqTrans
    ((skip (j := 8) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((skip (j := 8) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((skip (j := 8) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((hit 8 _ _ _ _ _ _).eqTrans (Dispatch.nextEq 8 _ _ _ _)))))

def routeEnd (k : Nat) (g x : Term n) :
    Proof Δ (.eq (.binary (route k) g (tagged 9 x)) (tagged 9 x)) :=
  (routeEq _ _ _).eqTrans ((Path.no (different (j := 9) (a := 7) (by decide) x) _ _).eqTrans
    (Path.no (different (j := 9) (a := 4) (by decide) x) _ _))

def compiled (k : Nat) (init : Program 1) (rest decide : Program 3) :=
  driverCode k init (send k rest) (updateAt decide)

def trace (q : Proof Δ (.eq (queue k init (send k rest) (updateAt decide) g i)
    (waiting (Control.callState ctx cs f log shelf) x))) :
    let d := compiled k init rest decide
    let v := regs k d g (.unary .succ i)
    Proof Δ (.conj (.eq (inputAt k d g i) (request (note (selectedKey ctx cs f)) (Carrier.formula true)))
      (.eq (queue k init (send k rest) (updateAt decide) g (.unary .succ i))
        (tagged 9 (pair v (pair (Control.callState ctx cs f log shelf) x))))) :=
  .conjIntro ((runOutside q).eqTrans (execute _ _ _ _ _ _ _ _ _ _ _))
    ((move q).eqTrans ((mapTwo (route k) (.refl _) (forward _ _ _ _ _ _)).eqTrans (routeEnd _ _ _)))

end Transfer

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
