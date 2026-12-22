import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedRows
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

namespace Unary
open Path.Retain
open Thin.NumericRows (tailTrees Start)
open Path.Retain.Rows (arg)
open Reindex

namespace NumberRows
open Arithmetic.Certificate.LiftNumber (number)
open Path.Retain.Related (Change)
def physicalPolicy {op : Change} (ρ : Program 2) : Path.Retain.Related.Kept.Preserved op ρ Path.Retain.Check.physical where
  read tree chk := .conjRight (Head.read tree chk)
  make dir tree chk kids :=
    Ledger.Physical.make _ _ (.conjIntro (Path.Retain.Related.physicalEntry dir (.conjLeft (Head.read tree chk))) kids)

def labelPolicy {op : Change} (ρ : Program 2) : Path.Retain.Related.Kept.Preserved op ρ Path.Retain.Check.ledger where
  read tree chk := .conjRight (readTree tree chk)
  make dir tree chk kids :=
    TreeCheck.make _ _ (.conjIntro (Path.Retain.Related.facts dir (.conjLeft (readTree tree chk))) kids)

def rowGuards (S : Start) (ready : Proof Δ (S.ready ctx)) (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (checks labels (snapshot k p b) ctx xs cs))
    (live : Proof Δ (Inputs.inRange ctx j)) :
    Proof Δ (Head.guards labels (snapshot k p b)
      (.binary Thin.NumericRows.program j (arg w a ctx xs cs))) := by
  let s := snapshot k p b
  let f := Env.get ctx j
  let x := Env.get xs j
  let c := Env.get cs j
  have prior := Parametric.Checked.take (Inputs.atRow rows live)
  have tree := Proof.conjLeft prior
  have ph := (Ledger.Physical.testEq s f x c).symmEq.eqTrans (Inputs.atRow (Proof.conjLeft chk) live)
  have tr := (TreeCheck.testEq labels s f x c).symmEq.eqTrans (Inputs.atRow (Proof.conjRight chk) live)
  have dir := S.beginAt ready live (owner c) a
  have eq := Thin.NumericRows.equation (Δ := Δ) j w a ctx xs cs
  exact .conjIntro
    (Path.Retain.Check.change (D := Path.Retain.Check.physical) (key := labels) (s := s) eq
      (Path.Retain.Related.Kept.preserve (physicalPolicy (op := S.action.toChange) _) dir tree ph))
    (Path.Retain.Check.change (D := Path.Retain.Check.ledger) (key := labels) (s := s) eq
      (Path.Retain.Related.Kept.preserve (labelPolicy (op := S.action.toChange) _) dir tree tr))

def liftChecks (S : Start) (ready : Proof Δ (S.ready ctx)) (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (checks labels (snapshot k p b) ctx xs cs)) :
    Proof Δ (checks labels (snapshot k p b) (imageOf number ctx) xs
      (tailTrees w a ctx xs cs)) := by
  let h := imageOf number ctx
  let s := snapshot k p b
  let t := tailTrees w a ctx xs cs
  have len := (Proof.conjLeft rows).eqTrans (Cert.Retype.length number ctx).symmEq
  refine .conjIntro (Inputs.build len (Thin.NumericRows.length _ _ _ _ _) (.impIntro ?_))
    (Inputs.build len (Thin.NumericRows.length _ _ _ _ _) (.impIntro ?_))
  · let pos := Inputs.witness (Inputs.inspect Ledger.Physical.test) (size h) (Inputs.bundle s h xs t)
    let P := Inputs.inRange h pos
    have live := Thin.NumericRows.original (ctx := ctx) (i := pos) (Δ := P :: Δ) assumeEq
    have ok := rowGuards S (PRA.under P ready) a (PRA.under P rows) (PRA.under P chk) live
    exact Inputs.change (Cert.Retype.atPosition _ live).symmEq (.refl _)
      (DynamicRows.read Thin.NumericRows.program (arg w a ctx xs cs) live).symmEq
      ((Ledger.Physical.testEq s _ _ _).eqTrans (.conjLeft ok))
  · let pos := Inputs.witness (Inputs.inspect TreeCheck.test) (size h) (Inputs.bundle (pair labels s) h xs t)
    let P := Inputs.inRange h pos
    have live := Thin.NumericRows.original (ctx := ctx) (i := pos) (Δ := P :: Δ) assumeEq
    have ok := rowGuards S (PRA.under P ready) a (PRA.under P rows) (PRA.under P chk) live
    exact Inputs.change (Cert.Retype.atPosition _ live).symmEq (.refl _)
      (DynamicRows.read Thin.NumericRows.program (arg w a ctx xs cs) live).symmEq
      ((TreeCheck.testEq labels s _ _ _).eqTrans (.conjRight ok))

end NumberRows
end Unary

namespace ArithmeticReturn
open Path.Retain
open Thin.NumericRows (tailTrees Start)
open Path.Retain.Rows (arg)
open Reindex
variable {next : Term n}

namespace NumberRows
open Arithmetic.Certificate.LiftNumber (number)
open Path.Retain.Related (Change)
def liftPolicy {op : Change} (ρ : Program 2) : Path.Retain.Related.Kept.Preserved op ρ Path.Retain.Check.deep where
  read tree chk := .conjRight (Nested.Right.ArithmeticCopy.read tree chk)
  make dir tree chk kids :=
    Deep.make _ _ (.conjIntro (Path.Retain.Related.truth dir
      (.conjLeft (Nested.Right.ArithmeticCopy.read tree chk))) kids)

def atSlot (S : Start) (ready : Proof Δ (S.ready ctx)) (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (Deep.aligned ctx xs cs)) (live : Proof Δ (Inputs.inRange ctx j)) :
    Proof Δ (Deep.ok (.binary Thin.NumericRows.program j (arg w a ctx xs cs))) := by
  let f := Env.get ctx j
  let x := Env.get xs j
  let c := Env.get cs j
  have tree := Proof.conjLeft (Parametric.Checked.take (Inputs.atRow rows live))
  have ok := (Deep.testEq f x c).symmEq.eqTrans (Inputs.atRow chk live)
  have dir := S.beginAt ready live (owner c) a
  have eq := Thin.NumericRows.equation (Δ := Δ) j w a ctx xs cs
  exact Nested.Right.ArithmeticCopy.recertify eq
    (Path.Retain.Related.Kept.preserve (key := .zero) (liftPolicy (op := S.action.toChange) _) dir tree ok)

def lift (S : Start) (ready : Proof Δ (S.ready ctx)) (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (Deep.aligned ctx xs cs)) :
    Proof Δ (Deep.aligned (imageOf number ctx) xs (tailTrees w a ctx xs cs)) := by
  let h := imageOf number ctx
  let t := tailTrees w a ctx xs cs
  have len := (Proof.conjLeft rows).eqTrans (Cert.Retype.length number ctx).symmEq
  refine Inputs.build len (Thin.NumericRows.length _ _ _ _ _) (.impIntro ?_)
  let j := Inputs.witness (Inputs.inspect Deep.test) (size h) (Inputs.bundle .zero h xs t)
  let P := Inputs.inRange h j
  have live := Thin.NumericRows.original (ctx := ctx) (i := j) (Δ := P :: Δ) assumeEq
  have moved := atSlot S (PRA.under P ready) a (PRA.under P rows) (PRA.under P chk) live
  exact Inputs.change (Cert.Retype.atPosition _ live).symmEq (.refl _)
    (DynamicRows.read Thin.NumericRows.program (arg w a ctx xs cs) live).symmEq
    ((Deep.testEq _ _ _).eqTrans moved)

end NumberRows
end ArithmeticReturn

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
open Path.Retain
open RebuildRows
open MobilePair.Bind (sealCheck regroup sealAt)
open Thin.NumericRows (tailTrees Start)
open Path.Retain.Rows (arg)

namespace NumberRows
open Arithmetic.Certificate.LiftNumber (number)
open Path.Retain.Related (Change)
def entryLift {op : Change} (dir : Proof Δ (Path.Retain.Related.link op.code t h v f y g))
    (old : Proof Δ (MobilePair.entry k labels tape bound s y g x)) :
    Proof Δ (MobilePair.entry k labels tape bound s v f x) := by
  let P := Formula.eq (hd f) .one
  have tag := (PRA.under P (op.tagAt dir)).eqTrans assumeEq
  have pts := op.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
  have dot := mapTwo getDefault (.refl (dots s)) (Proof.conjRight pts)
  refine .impIntro (Seal.mapAt (mapOne .leftCode dot)
    (mapTwo getDefault (.refl labels) (mapOne .leftCode (mapOne .rightCode dot)))
    (.impElim (PRA.under P old) tag) ?_)
  intro A B data
  exact MobilePair.change (PRA.under A (PRA.under B (.conjLeft pts)))
    (PRA.under A (PRA.under B (.conjRight pts))) (.refl _) data

def sealProof {op : Change} (k : Nat) (ρ : Program 2) : Path.Retain.Related.Kept.Preserved op ρ (sealCheck k) where
  read := by
    intro n Γ N p s log y g x c key tree chk
    have raw := Proof.conjRight (MobilePair.Tree.read tree ((regroup k key s c).eqTrans chk))
    have l := (regroup k (Δ := Γ) key s (lhs c)).symmEq
    have r := (regroup k (Δ := Γ) key s (rhs c)).symmEq
    refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
    · have h := Proof.impElim (PRA.under (.eq (hd g) (.numeral 9)) (.conjLeft raw)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft h)) ((PRA.under _ r).eqTrans (.conjRight h))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight raw))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight raw))) assumeEq)
  make := by
    intro n Γ N p s log y g x c key t h₀ v f a b dir tree chk kids
    have h := Proof.conjLeft (MobilePair.Tree.read tree ((regroup k key s c).eqTrans chk))
    have l  := regroup k (Δ := Γ) key s a
    have r  := regroup k (Δ := Γ) key s b
    refine (regroup k _ _ _).symmEq.eqTrans (MobilePair.Tree.make _ _ (.conjIntro (entryLift dir h)
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
    · have both := Proof.impElim (PRA.under (.eq (hd f) (.numeral 9)) (.conjLeft kids)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft both)) ((PRA.under _ r).eqTrans (.conjRight both))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight kids))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight kids))) assumeEq)

def liftOne (S : Start) (ready : Proof Δ (S.ready ctx)) (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (Vault.aligned k labels tape (snapshot k p b) ctx xs cs))
    (live : Proof Δ (Inputs.inRange ctx j)) :
    Proof Δ (MobilePair.Tree.ok k labels tape (size tape) (snapshot k p b)
      (.binary Thin.NumericRows.program j (arg w a ctx xs cs))) := by
  let f := Env.get ctx j
  let x := Env.get xs j
  let c := Env.get cs j
  let s := snapshot k p b
  have tree := Proof.conjLeft (Parametric.Checked.take (Inputs.atRow rows live))
  have ok := (Vault.testEq k labels tape s f x c).symmEq.eqTrans (Inputs.atRow chk live)
  have dir := S.beginAt ready live (owner c) a
  have eq := Thin.NumericRows.equation (Δ := Δ) j w a ctx xs cs
  have moved := Path.Retain.Related.Kept.preserve (key := pair (pair labels tape) (size tape)) (sealProof (op := S.action.toChange) k _) dir tree
    ((sealAt k labels tape (size tape) s c).eqTrans ok)
  exact (sealAt k labels tape (size tape) s _).symmEq.eqTrans
    (Path.Retain.Check.change (D := sealCheck k) eq moved)

def liftAll (S : Start) (ready : Proof Δ (S.ready ctx)) (a : Term n)
    (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (chk : Proof Δ (Vault.aligned k labels tape (snapshot k p b) ctx xs cs)) :
    Proof Δ (Vault.aligned k labels tape (snapshot k p b) (imageOf number ctx) xs
      (tailTrees w a ctx xs cs)) := by
  let h := imageOf number ctx
  let t := tailTrees w a ctx xs cs
  have len := (Proof.conjLeft rows).eqTrans (Cert.Retype.length number ctx).symmEq
  refine Inputs.build len (Thin.NumericRows.length _ _ _ _ _) (.impIntro ?_)
  let j := Inputs.witness (Inputs.inspect (Vault.test k)) (size h)
    (Inputs.bundle (Vault.params labels tape (snapshot k p b)) h xs t)
  let P := Inputs.inRange h j
  have live := Thin.NumericRows.original (ctx := ctx) (i := j) (Δ := P :: Δ) assumeEq
  have moved := liftOne S (PRA.under P ready) a (PRA.under P rows) (PRA.under P chk) live
  exact Inputs.change (Cert.Retype.atPosition _ live).symmEq (.refl _)
    (DynamicRows.read Thin.NumericRows.program (arg w a ctx xs cs) live).symmEq
    ((Vault.testEq _ _ _ _ _ _ _).eqTrans moved)

end NumberRows
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
open Thin.NumericRows (tailTrees Start)
open Path.Retain.Rows (arg)
open Cert.Retype (atPosition)
namespace NumberRows
open Arithmetic.Certificate.LiftNumber (number)
open Path.Retain.Related (Change)
def row (S : Start) (ready : Proof Δ (S.ready ctx)) (live : Proof Δ (Inputs.inRange ctx j)) (G : Path.Retain.TagReturn.Guard) (a : Term n) (old : Proof Δ (Parametric.Checked.usable G.op N p s log w
    (Env.get ctx j) (Env.get xs j) (Env.get cs j))) :
    Proof Δ (Parametric.Checked.usable G.op N p s log (Env.extended true w a)
      (.unary number (Env.get ctx j)) (Env.get xs j) (.binary Thin.NumericRows.program j (arg w a ctx xs cs))) :=
  attach (Path.Retain.PhysicalReturn.extendSame true a (.conjRight old))
    (Parametric.changeCert (Thin.NumericRows.equation _ _ _ _ _ _) (Path.Retain.Related.Packet.rebuildValid (op := S.action.toChange) (k := G) (S.beginAt ready live (owner (Env.get cs j)) a) (.conjLeft old)))

def liftContext (S : Start) (ready : Proof Δ (S.ready ctx)) (G : Path.Retain.TagReturn.Guard) (a : Term n) (old : Proof Δ (Parametric.Checked.checks G.op N p s log w ctx xs cs)) :
    Proof Δ (Parametric.Checked.checks G.op N p s log (Env.extended true w a)
      (imageOf number ctx) xs (tailTrees w a ctx xs cs)) := by
  refine Inputs.build ((Proof.conjLeft old).eqTrans (Cert.Retype.length _ _).symmEq)
    (Thin.NumericRows.length _ _ _ _ _) (.impIntro ?_)
  let h := imageOf number ctx
  let test := Parametric.Checked.test G.op
  let base := ProofTree.Context.base N p s log (Env.extended true w a)
  let pos := Inputs.witness (Inputs.inspect test) (size h) (Inputs.bundle base h xs (tailTrees w a ctx xs cs))
  let P := Inputs.inRange h pos
  have live := Thin.NumericRows.original (ctx := ctx) (i := pos) (Δ := P :: Δ) assumeEq
  have prior := Parametric.Checked.take (Inputs.atRow (PRA.under P old) live)
  exact Inputs.change (atPosition _ live).symmEq (.refl _)
    (Depth.Ledger.DynamicRows.read Thin.NumericRows.program (arg w a ctx xs cs) live).symmEq
    (Parametric.Checked.give (row S (PRA.under P ready) live G a prior))

end NumberRows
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
