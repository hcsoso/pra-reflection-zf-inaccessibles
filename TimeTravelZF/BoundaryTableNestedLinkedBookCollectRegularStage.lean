import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularBirth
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

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Service
namespace Regular
variable {other alternate : Program 3} {args vals certs origin : Term n}

/-- Save the entire service request together with the register after the
refill. The original source branch remains available to the next offer. -/
def retain : Program 3 := Program.pairCode.apply₂ (constNat 3 16) (.proj 1)

def selectNext (alternate : Program 3) :=
  Program.ifZero.apply₃ (Program.pred.apply₁ (modeCode.apply₁ queuePart)) retain alternate

def next (alternate fallback : Program 3) :=
  switchAt 10 (selectNext alternate) fallback

def route (k : Nat) (alternate fallback : Program 3) (i v g x : Term n) :
    Proof Δ (.eq (.ternary (Block.updatesAt (update k (next alternate fallback))) i (pair v (tagged 9 x)) g)
      (.ternary (selectNext alternate) i (pair v (tagged 9 x)) g)) :=
  (Dispatch.skip (j := 9) (a := 11) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 12) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 13) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 14) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 15) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 8) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 5) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 6) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 3) (by decide) _ _ _ _ _ _).eqTrans
    ((Dispatch.skip (j := 9) (a := 9) (by decide) _ _ _ _ _ _).eqTrans
    (hit 9 _ _ _ _ _ _))))))))))

def retainEq (i v g u log shelf origin : Term n)
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f))))) :
    let q := request u args certs f log shelf origin
    Proof Δ (.eq (.ternary (selectNext alternate) i (pair v q) g) (tagged 15 (pair v q))) := by
  let q := request u args certs f log shelf origin
  let σ := Generate.triple i (pair v q) g
  have test := (unaryComp modeCode queuePart σ (queueEq (Δ := Δ) i g (.refl _))).eqTrans
    ((modeEq _ _ _ _ _ _ _).eqTrans (regularMode reg))
  have cond := (unaryComp .pred _ σ test).eqTrans (predSucc _)
  have kept : Proof Δ (.eq (.ternary retain i (pair v q) g) (tagged 15 (pair v q))) :=
    binaryComp .pairCode _ (.proj 1) σ (numeralEquation _ _) (.equation (.proj 1 σ))
  exact (ternaryComp .ifZero _ retain alternate σ cond kept (.refl _)).eqTrans (zeroBranch _ _)

def staged (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels shelf args certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let emit := emitAt k (program k other rest)
  let decide := update k (next alternate fallback)
  let pol := Block.policyAt k init emit decide
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let q := request (Batch.Mixed.reg k pol g j) args certs f log shelf origin
  Formula.conj (result k init other rest (next alternate fallback) scanner a i table log labels shelf args certs f)
    (.eq (Block.queued k init emit decide g m) (tagged 15 (pair (Batch.Mixed.reg k pol g m) q)))

def stage
    (ins : Proof Δ (Synthesis.inputs k init (program k other rest) (next alternate fallback)
      a i table log labels w shelf args vals certs f))
    (h : Proof Δ (pending k init (program k other rest) (next alternate fallback) scanner
      a i table log labels w shelf args certs f origin))
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f))))) :
    Proof Δ (staged k init other rest alternate fallback scanner a i table log labels shelf args certs f origin) := by
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  exact .conjIntro (run ins h reg) ((Proof.conjRight (Controller.output q)).eqTrans
    ((route k alternate fallback _ _ _ _).eqTrans (retainEq _ _ _ _ _ _ _ reg)))

def stageLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let z := selectedKey args certs f
  Formula.imp (Synthesis.inputs k init (program k other rest) (next alternate fallback) a i table log labels w shelf args vals certs f)
    (.imp (pending k init (program k other rest) (next alternate fallback) scanner a i table log labels w shelf args certs f origin)
      (.imp (Transfer.Dest.regular (note z) (refAt (fst z))) (staged k init other rest alternate fallback scanner a i table log labels shelf args certs f origin)))

def stageProof (a i table log labels w shelf args vals certs f origin : Term n) :
    Proof Δ (stageLaw k init other rest alternate fallback scanner a i table log labels w shelf args vals certs f origin) :=
  .impIntro (.impIntro (.impIntro (stage (alternate := alternate) (other := other) (init := init) (rest := rest) (fallback := fallback)
    (scanner := scanner) (a := a) (i := i) (table := table) (log := log) (w := w) (shelf := shelf)
    (vals := vals) (origin := origin) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def stageInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (stageLaw k init other rest alternate fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact stageProof _ _ _ _ _ _ _ _ _ _ _ _

end Regular
end Service

end Collection

end Book

end Tail

end Selected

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
