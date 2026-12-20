import TimeTravelZF.BoundaryTIProvenanceFrozenDynamicNumber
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

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace DynamicNumber
open Ledger
open Path.Retain
variable {term₀ : Aux.Num}

open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize (formula binder)

def subject (A : Aux.F) (params : List (Term n)) (i : Term n) := formula (i :: params) 0 A
def goal (A : Aux.F) (params : List (Term n)) := tagTerm 11 (formula params 1 A)
def value (x i : Term n) := tagTerm 4 (pair i x)
def body (A : Aux.F) (params : List (Term n)) (i w x c : Term n) :=
  DynamicLift.rebuild params 1 A (Env.extended true w i) x c

def cert (A : Aux.F) (params : List (Term n)) (i w x c : Term n) :=
  TreeScan.node (Cert.header (goal A params) (value x i) w .zero) (body A params i w x c) .zero

def packed (A : Aux.F) (params : List (Term n)) (i : Term n)
    (old : Proof Δ (Shelf.entry k N table p b log bound w (subject A params i) x c))
    (extra : Proof Δ (Synthesis.guards labels (snapshot k p b) c)) :
    Proof Δ (Service.Least.verified k labels N table p b (snapshot k p b) log bound w
      (goal A params) (value x i) (cert A params i w x c)) := by
  have ownerEq := Proof.conjRight old
  have objects := (Proof.conjLeft ownerEq).symmEq.eqTrans (Proof.conjLeft (Env.extendEq true w i)).symmEq
  have link := (mapTwo (Library.Partial.Walk.run true) (.refl (subject A params i))
    (Proof.conjRight ownerEq).symmEq).eqTrans (binder w params A i)
  have src := Proof.conjLeft old
  have tree := DynamicLift.inverseCorrect (i::params) params 0 1 A objects link src
  have root := Proof.conjLeft extra
  have edges := LeastEdges.dynamicNumbers (i::params) params 0 1 A objects src (.conjLeft root)
  have slots := LeastSlots.dynamicNumbers (i::params) params 0 1 A objects link src (.conjRight root)
  have deep := LeastDeep.dynamicNumbers (i::params) params 0 1 A link src (.conjRight extra)
  exact .conjIntro (Nested.packNumber .zero .zero tree)
    (.conjIntro (.conjIntro (Ledger.Physical.number edges) (TreeCheck.number slots))
      (Minimum.NestedAnswer.dynamicNumber params A (ProofTree.leftField 4 _ _) tree deep))

def sealAtNumber (A : Aux.F) (params : List (Term n)) (i : Term n)
    (old : Proof Δ (Shelf.entry k N table p b log bound w (subject A params i) x c))
    (ok : Proof Δ (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p b) c)) :
    Proof Δ (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p b) (cert A params i w x c)) :=
  MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 11) (j := 1) (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro (ProofTree.inactive (by decide))
      (.impIntro (PRA.under _ (Lower.dynamicMobile (i::params) params 0 1 A ((Proof.conjLeft (Proof.conjRight old)).symmEq.eqTrans (Proof.conjLeft (Env.extendEq true w i)).symmEq) (Proof.conjLeft old) ok))))))

def packet (G : TagReturn.Guard) (A : Aux.F) (params : List (Term n)) (i : Term n)
    (old : Proof Δ (Parametric.Checked.usable G.op N p s log w (subject A params i) x c)) :
    Proof Δ (Parametric.valid G.op N p s log w (goal A params) (value x i) (cert A params i w x c)) := by
  exact TagReturn.packNumber (k := G) .zero .zero
    (Lower.dynamicGuard G (i::params) params 0 1 A (Proof.conjLeft old))

def items (A : Aux.F) (params : List (Term n)) (ctx : Term n) := TreeScan.push (goal A params) ctx
def replies (A : Aux.F) (params : List (Term n)) (i : Term n) (_w ctx xs : Term n) :=
  TreeScan.push (value (Inputs.pick ctx xs (subject A params i)) i) xs
def proofs (A : Aux.F) (params : List (Term n)) (i : Term n) (w ctx xs cs : Term n) :=
  TreeScan.push (cert A params i w (Inputs.pick ctx xs (subject A params i)) (Inputs.pick ctx cs (subject A params i))) cs

def extend (A : Aux.F) (params : List (Term n)) (i : Term n)
    (old : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (hit : Proof Δ (mem ctx (subject A params i))) :
    Proof Δ (Synthesis.ready k N table p b log bound w (items A params ctx) (replies A params i w ctx xs)
      (proofs A params i w ctx xs cs) labels) := by
  have rows := Proof.conjLeft old
  have tail := Proof.conjRight old
  have chk := Proof.conjLeft tail
  have ph := Proof.conjLeft chk
  have tr := Proof.conjRight chk
  have deep := Proof.conjRight tail
  have entry := packed A params i (Shelf.select rows hit) (.conjIntro
    (.conjIntro (Ledger.Physical.select ph hit) (TreeCheck.select tr hit)) (Deep.select deep hit))
  have data := Proof.conjRight entry
  exact .conjIntro (Shelf.insert rows (.conjLeft entry))
    (.conjIntro (.conjIntro
      (Ledger.Physical.add ph (.conjLeft (.conjLeft data)))
      (TreeCheck.add tr (.conjRight (.conjLeft data))))
      (Deep.add deep (.conjRight data)))

def protect (A : Aux.F) (params : List (Term n)) (i : Term n)
    (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (safe : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs))
    (hit : Proof Δ (mem ctx (subject A params i))) :
    Proof Δ (Vault.checked k labels tape (snapshot k p b) w (items A params ctx)
      (replies A params i w ctx xs) (proofs A params i w ctx xs cs)) := by
  have guards := Proof.conjRight safe
  exact Vault.includeHead safe
    (sealAtNumber A params i (Shelf.select old hit) (Vault.select (.conjLeft safe) hit))
    (packet Left.ReserveCheck.packetGuard A params i (Parametric.Checked.take
      (.conjRight (.conjRight (Inputs.select (Proof.conjLeft guards) hit)))))
    (packet (Check.packetGuard k) A params i (Parametric.Checked.take
      (.conjRight (.conjRight (Inputs.select (Proof.conjRight guards) hit)))))

end DynamicNumber
end Numeric
end Outer
end Vault
end Cross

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
