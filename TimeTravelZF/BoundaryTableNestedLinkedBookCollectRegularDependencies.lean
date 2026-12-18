import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularReframe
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
namespace Refill
open Seal.Regular (goal memberFormula memberTree depsCtx stash)
open Seal.Regular.Gate (firstRep)
variable {other alternate : Program 3} {args vals certs origin : Term n}

def prepared (k : Nat) (N table log labels shelf z y m : Term n) (dst : Row n) :=
  let a := firstRep (Annotation.frame (note z))
  let d := Env.get (savedXs z) .zero
  let c := Env.get (savedTrees shelf z) .zero
  Synthesis.ready k N table dst.log dst.board log (size log) (Seal.Regular.frame a y) depsCtx
    (stash d m) (pairTrees a y d c m) labels

def prepare (ctx : Proof Δ (Selected.contextAt k N table log shelf z dst))
    (reg : Proof Δ (Transfer.Dest.regular (note z) (refAt (fst z))))
    (fresh : Proof Δ (membership labels (snapshot k dst.log dst.board) y
      (firstRep (Annotation.frame (note z))) m)) :
    Proof Δ (prepared k N table log labels shelf z y m dst) := by
  let t := note z
  let c := Env.get (savedTrees shelf z) .zero
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight reg))
  have slot : Proof Δ (Travel.slot (savedCtx z) .zero (Exit.neg goal)) :=
    (mapTwo Lists.lookup eq (.refl .zero)).eqTrans (lookupFirst _ _)
  have entry := Parametric.Checked.take (Inputs.atRow ctx (Grid.inside slot))
  have deny := Parametric.relabel (.refl _) (Inputs.value slot) (.refl _) (.conjLeft entry)
  have reps := Proof.conjLeft (Env.unpack (Proof.conjLeft (Proof.conjRight reg)))
  have frame := (Proof.conjLeft (ProofTree.Context.branchEnv (Δ := Δ) (counter t) (Annotation.frame t))).eqTrans reps
  have os := (Proof.conjLeft (Proof.conjRight entry)).symmEq.eqTrans frame
  have first : Proof Δ (Travel.slot (Env.obj (owner c)) .zero (firstRep (Annotation.frame t))) :=
    (mapTwo Lists.lookup os (.refl .zero)).eqTrans (lookupFirst _ _)
  exact assemble first deny fresh

def dependencies (k : Nat) (init : Program 1) (other rest alternate fallback : Program 3)
    (a i table log labels shelf args certs f : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k (program k other rest)) (update k (Regular.next alternate fallback))
  let dst := Batch.Mixed.now k pol g (.unary .succ (.unary .succ i))
  prepared k (header g).budget table log labels shelf (selectedKey args certs f)
    (Regular.candidate k g args certs f) (payload k g args certs f) dst

def obtainPair
    (h : Proof Δ (pending k init (program k other rest) (Regular.next alternate fallback) scanner
      a i table log labels w shelf args certs f origin))
    (reg : Proof Δ (Transfer.Dest.regular (note (selectedKey args certs f))
      (refAt (fst (selectedKey args certs f)))))
    (st : Proof Δ (staged k init other rest alternate fallback scanner a i table log labels shelf args certs f origin)) :
    Proof Δ (dependencies k init other rest alternate fallback a i table log labels shelf args certs f) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (emitAt k (program k other rest)) (update k (Regular.next alternate fallback))
  let src := Batch.Mixed.now k pol g (.unary .succ i)
  let dst := Batch.Mixed.now k pol g (.unary .succ (.unary .succ i))
  have landed := Proof.conjLeft h
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed)))
  have ctx := Proof.conjLeft (Proof.conjRight info)
  have step := Proof.conjLeft (Proof.conjRight (Proof.conjLeft st))
  have rows := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have transferred := Refill.context (src := src) (dst := dst) (j := Regular.candidate k g args certs f)
    ctx (.conjLeft (.conjRight rows)) (.conjLeft rows)
  exact prepare (dst := dst) (z := selectedKey args certs f) (shelf := shelf) transferred reg (.conjRight (renewed st))

def dependenciesLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels w shelf args vals certs f origin : Term n) :=
  let z := selectedKey args certs f
  Formula.imp (Synthesis.inputs k init (program k other rest) (next alternate fallback) a i table log labels w shelf args vals certs f)
    (.imp (pending k init (program k other rest) (next alternate fallback) scanner a i table log labels w shelf args certs f origin)
      (.imp (Transfer.Dest.regular (note z) (refAt (fst z))) (.conj (staged k init other rest alternate fallback scanner a i table log labels shelf args certs f origin)
        (.conj (after k init other rest alternate fallback a i labels args certs f)
          (dependencies k init other rest alternate fallback a i table log labels shelf args certs f)))))

def dependenciesProof (a i table log labels w shelf args vals certs f origin : Term n) :
    Proof Δ (dependenciesLaw k init other rest alternate fallback scanner a i table log labels w shelf args vals certs f origin) := by
  unfold dependenciesLaw
  repeat apply Proof.impIntro
  have h := stage (alternate := alternate) (other := other) (init := init) (rest := rest) (fallback := fallback)
    (scanner := scanner) (a := a) (i := i) (table := table) (log := log) (w := w) (shelf := shelf)
    (vals := vals) (origin := origin) (args := args) (certs := certs) (labels := labels) (f := f) (k := k)
    (Δ := Transfer.Dest.regular (note (selectedKey args certs f)) (refAt (fst (selectedKey args certs f))) ::
      pending k init (program k other rest) (Regular.next alternate fallback) scanner a i table log labels w shelf args certs f origin ::
      Synthesis.inputs k init (program k other rest) (Regular.next alternate fallback) a i table log labels w shelf args vals certs f :: Δ)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  exact .conjIntro h (.conjIntro (renewed h) (obtainPair (w := w)
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)) h))

def dependenciesInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (dependenciesLaw k init other rest alternate fallback scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact dependenciesProof _ _ _ _ _ _ _ _ _ _ _ _

end Refill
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
