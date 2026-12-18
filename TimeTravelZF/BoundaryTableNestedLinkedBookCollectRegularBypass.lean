import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularStage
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

/-- The four remaining services receive the original arguments. -/
def skip {d : Nat} (primary secondary : Program 3) (i v g : Term n)
    (test : Proof Δ (.eq (.unary modeCode q) (.numeral (d+2)))) :
    Proof Δ (.eq (.ternary (Program.ifZero.apply₃ (Program.pred.apply₁ (modeCode.apply₁ queuePart))
        primary secondary) i (pair v q) g) (.ternary secondary i (pair v q) g)) := by
  let σ := Generate.triple i (pair v q) g
  have h := (unaryComp modeCode queuePart σ (queueEq (Δ := Δ) i g (.refl _))).eqTrans test
  have e := (unaryComp .pred _ σ h).eqTrans (predSucc (.numeral (d+1)))
  exact (ternaryComp .ifZero _ primary secondary σ e (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def forwarded (k d : Nat) (init : Program 1) (other rest alternate fallback : Program 3)
    (a i args certs f log shelf origin : Term n) :=
  let g := SourceBudget.input k a
  let emit := emitAt k (program k other rest)
  let decide := update k (next alternate fallback)
  let pol := Block.policyAt k init emit decide
  let j := Term.unary .succ i
  let m := Term.unary .succ j
  let v := Batch.Mixed.reg k pol g j
  let u := Batch.Mixed.reg k pol g m
  let q := request v args certs f log shelf origin
  Formula.conj (.eq (mode (note (selectedKey args certs f))) (.numeral (d+2)))
    (.conj (.eq (Command.pointer (Batch.Mixed.now k pol g j).board) .zero)
      (.conj (.eq (Batch.Mixed.action k pol g j) (.ternary other j (pair v q) g))
        (.eq (Block.queued k init emit decide g m) (.ternary alternate (pair j v) (pair u q) g))))

def bypass {d : Nat}
    (ins : Proof Δ (Synthesis.inputs k init (program k other rest) (next alternate fallback)
      a i table log labels w shelf args vals certs f))
    (h : Proof Δ (pending k init (program k other rest) (next alternate fallback) scanner
      a i table log labels w shelf args certs f origin))
    (test : let g := SourceBudget.input k a
            let emit := emitAt k (program k other rest)
            let decide := update k (next alternate fallback)
            Proof Δ (.eq (.unary modeCode (Block.queued k init emit decide g (.unary .succ i))) (.numeral (d+2)))) :
    Proof Δ (forwarded k d init other rest alternate fallback a i args certs f log shelf origin) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k (program k other rest)) (update k (next alternate fallback))
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have tag := (mapOne modeCode q).symmEq.eqTrans test
  have kind := (modeEq _ _ _ _ _ _ _).symmEq.eqTrans tag
  have ne : Proof Δ (Formula.eq (mode (note (selectedKey args certs f))) .one).neg :=
    .impIntro (.impElim (Anchor.distinct (d+2) 1 (by omega))
      ((PRA.under _ kind.symmEq).eqTrans assumeEq))
  have pin := freeReturn (g := g) (policy := pol) (i := i) (.conjLeft (.conjLeft ins))
    (.conjLeft (.conjRight (.conjRight ins))) (.conjLeft (.conjLeft h)) ne
  have output := Controller.output q
  exact .conjIntro kind (.conjIntro pin (.conjIntro
    ((Proof.conjLeft output).eqTrans ((trigger _ _ _ _ _ _ _).eqTrans
      (skip (resetAt k) other _ _ _ tag)))
    ((Proof.conjRight output).eqTrans ((route _ _ _ _ _ _ _).eqTrans
      (skip retain alternate _ _ _ tag)))))

def bypassLaw (k d : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let g := SourceBudget.input k a
  let emit := emitAt k (program k other rest)
  let decide := update k (next alternate fallback)
  let q := Block.queued k init emit decide g (.unary .succ i)
  Formula.imp (Synthesis.inputs k init (program k other rest) (next alternate fallback) a i table log labels w shelf args vals certs f)
    (.imp (pending k init (program k other rest) (next alternate fallback) scanner a i table log labels w shelf args certs f origin)
      (.imp (.eq (.unary modeCode q) (.numeral (d+2)))
        (forwarded k d init other rest alternate fallback a i args certs f log shelf origin)))

def bypassProof {d : Nat} (a i table log labels w shelf args vals certs f origin : Term n) :
    Proof Δ (bypassLaw k d init other rest alternate fallback scanner a i table log labels w shelf args vals certs f origin) :=
  .impIntro (.impIntro (.impIntro (bypass (d := d) (alternate := alternate) (other := other) (init := init) (rest := rest) (fallback := fallback)
    (scanner := scanner) (a := a) (i := i) (table := table) (log := log) (w := w) (shelf := shelf)
    (vals := vals) (origin := origin) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def bypassInPRA (k d : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (bypassLaw k d init other rest alternate fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact bypassProof _ _ _ _ _ _ _ _ _ _ _ _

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
