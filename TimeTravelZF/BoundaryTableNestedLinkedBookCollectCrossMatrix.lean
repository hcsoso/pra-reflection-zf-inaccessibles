import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossCombine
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
namespace Answer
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

open Support.Check.Origin (colMatrix)

def travelData (k : Nat) (N p b w : Term n) :=
  let r := prior w
  let a := keyRecord k N w
  Travel.fields a (Return.marker k N p (debit b)) a r (rep w)

def finalState (k : Nat) (N p b w : Term n) :=
  snapshot k (savedPage p (debit b)) (joined k N p b w)

def selfAt (N p w : Term n) (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (Travel.Agreement.agrees (finalState k N p b w) x x) := by
  let u := debit b
  let q := travelData k N p b w
  let ar := archive k (savedPage p u)
  let B := Return.now k N p u
  exact Paste.diagonal k ar u B q
    (replaceBound (Paste.sizeEq k ar u B q).symmEq (.refl _) (Merge.leftBound B q (Batch.chargedLive hx)))

def diagonalRows (p : Term n) (old : Proof Δ (saved k N b w))
    (live : Proof Δ (Env.live (prior w) h)) :
    Proof Δ (Rows.done (finalState k N p b w) h h h) := by
  have data := Proof.conjRight (Proof.conjRight old)
  have bound := withinPrev (Paste.boundOf (Proof.conjLeft (Proof.conjRight data)))
  have early : Proof Δ (Env.live (width k b) h) := Env.enlarge live bound
  refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
  let s := finalState k N p b w
  let i := Inputs.witness (Inputs.inspect (Rows.test false)) (size h)
    (Inputs.bundle (Rows.positions s .zero .zero .zero) h h h)
  let P := Inputs.inRange h i
  exact Rows.encode (selfAt N p w (Env.everyIndex (PRA.under P early) i))

def oldEnv (t u y : Term n) :=
  Env.extended false (Env.extended false (ProofTree.Context.resume t) u) y

def newEnv (k : Nat) (b w u y : Term n) :=
  Env.extended false (receiverAt u (image k (debit b) (rep w)) (argsOf w)) y

def matrix (w : Term n) := colMatrix (snd (bodyOf w))

def relationAt (k : Nat) (N p b t u y : Term n) :=
  let w := Annotation.frame t
  Path.Retain.PhysicalReturn.matchAt (finalState k N p b w)
    (oldEnv t u y) (newEnv k b w u y) (matrix w) (matrix w)

def alignMatrix
    (old : Proof Δ (saved k N b (Annotation.frame t)))
    (safe : Proof Δ (Safe.collection N (snapshot k p b) t r))
    (hu : Proof Δ (inBoard k b u)) (hy : Proof Δ (inBoard k b y)) :
    Proof Δ (relationAt k N p b t u y) := by
  let w := Annotation.frame t
  let ps := argsOf w
  let j := image k (debit b) (rep w)
  have scope := Proof.conjLeft (Proof.conjRight safe)
  have rows := diagonalRows p old (Proof.conjLeft scope)
  have cmp := Seal.Back.skipRoof (rep w) j rows (.conjRight (.conjRight scope))
    (selfAt N p w hu) (selfAt N p w hy)
  have init := ProofTree.Context.branchEnv (Δ := Δ) (Annotation.counter t) w
  have out := Env.unpack (Proof.refl (Δ := Δ) (receiverAt u j ps))
  have first := Env.extendEq (Δ := Δ) false (ProofTree.Context.resume t) u
  have second := Env.extendEq (Δ := Δ) false (Env.extended false (ProofTree.Context.resume t) u) y
  have last := Env.extendEq (Δ := Δ) false (receiverAt u j ps) y
  have prev := (Proof.conjLeft first).eqTrans (mapTwo .nodeCode (.refl _) (objects t (Proof.conjLeft old)))
  have left := (Proof.conjLeft second).eqTrans (mapTwo .nodeCode (.refl _) prev)
  have right := (Proof.conjLeft last).eqTrans (mapTwo .nodeCode (.refl _) (Proof.conjLeft out))
  have link := ObjectWalk.Reverse.resetRight right cmp
  have walk := ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight left (ObjectWalk.Reverse.flipValid link))
  have tail := Proof.conjRight (Proof.conjRight (Proof.conjRight safe))
  have shape := Support.Check.Scope.extract (Proof.conjRight (Proof.conjRight (Proof.conjRight tail)))
  have nil := (Proof.conjRight init).eqTrans (Proof.conjLeft (Proof.conjRight (Proof.conjRight shape)))
  have nums := (Proof.conjRight second).eqTrans ((Proof.conjRight first).eqTrans nil)
  have same := nums.eqTrans ((Proof.conjRight last).eqTrans (Proof.conjRight out)).symmEq
  exact .conjIntro (.conjLeft (Paste.physical k (archive k (savedPage p (debit b))) (debit b)
    (Return.now k N p (debit b)) (travelData k N p b w)))
    (.conjIntro (Links.formulaEq (.refl _)) (.conjIntro (Cert.Vault.Frozen.codeEq same (.refl _)) walk))

def matrixLaw (k : Nat) (N p b t r u y : Term n) :=
  Formula.imp (saved k N b (Annotation.frame t))
    (.imp (Safe.collection N (snapshot k p b) t r)
    (.imp (inBoard k b u) (.imp (inBoard k b y) (relationAt k N p b t u y))))

def matrixInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (matrixLaw k (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact alignMatrix (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Answer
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
