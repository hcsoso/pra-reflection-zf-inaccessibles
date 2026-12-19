import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectPersist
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace LocalPair
open Path.Retain
variable {level₀ : Term n}
def extendRows (d₀ : Callback) (j : Nat)
    (old : Proof Δ (packedRows (j+1) init rest decide scanner a i table log labels tape w shelf ctx xs cs))
    (h : let k := j+1
         let g := SourceBudget.input k a
         let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
         Proof Δ (d₀.issued k scanner a (header g).budget table src.log src.board log labels tape shelf x z u l A d y)) :
    let k := j+1
    let N := (header (SourceBudget.input k a)).budget
    let after := d₀.logAt k N x z u A d log y
    Proof Δ (packedRows k init rest decide scanner a i table after labels tape w (snoc shelf .zero) ctx xs cs) := by
  let k := j+1
  let N := (header (SourceBudget.input k a)).budget
  have cur := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft old))
  have prior := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have safe := addCallback d₀ N x z u A d y (withinPrev (d₀.price j a)) prior
  exact appendRows old safe (.conjLeft (.conjRight h))

def goal : Term n := form (rawQ 1 2 0)
def context : Term n := Service.Least.two goal (Exit.neg goal)
def journal (k : Nat) (N log w : Term n) (src : Row n) :=
  let b := debit src.board
  let u := firstPage k N src
  Callback.counter.logAt k N (width k b) (width k u) u (size src.log) (size (savedPage src.log b)) log w
def item (k : Nat) (N log w : Term n) (src : Row n) :=
  let b := debit src.board
  let u := firstPage k N src
  Callback.counter.itemAt k N (width k b) (width k u) u .zero (size src.log) (size (savedPage src.log b)) log w
def valuesAt (k : Nat) (N log w q x : Term n) (src : Row n) :=
  Service.Least.two (boundItem w q (item k N log (Env.extended false w q) src)).value (rhs x)
def certsAt (k : Nat) (N log w q c : Term n) (src : Row n) :=
  Service.Least.two (boundItem w q (item k N log (Env.extended false w q) src)).cert (lhs c)

def protectedRows (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape shelf args certs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let m := Term.unary .succ i
  let t := note (selectedKey args certs f)
  let u := ProofTree.Context.resume t
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let v := receiverFrame t x
  let q := upper k pol g m (pt u .one)
  let y := Env.extended false v q
  let src := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let L := journal k N log y src
  Formula.conj (packedRows k init (Service.emitAt k rest) (Service.update k fallback) scanner a
    (Ordinary.bump 3 i) table L (padLabels (padLabels labels 2) 2) (padLabels (padLabels tape 2) 2)
    v (snoc shelf .zero) context (valuesAt k N log v q x src) (certsAt k N log v q c src))
    (pagesAt k init rest fallback a (Ordinary.bump 3 i) L)

def protect (j : Nat)
    (h : Proof Δ (issued (j+1) init rest fallback scanner a i table log labels tape w shelf args certs f origin))
    (cmd : Proof Δ (commands (j+1) init rest fallback a i args certs f)) :
    Proof Δ (protectedRows (j+1) init rest fallback scanner a i table log labels tape shelf args certs f) := by
  let k := j+1
  let g := SourceBudget.input k a
  let N := (header g).budget
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let m := Term.unary .succ i
  let t := note (selectedKey args certs f)
  let u := ProofTree.Context.resume t
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let v := receiverFrame t x
  let q := upper k pol g m (pt u .one)
  let y := Env.extended false v q
  let src := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  have both := Proof.conjRight h
  have alloc := Proof.conjLeft both
  have info := Proof.conjRight (Proof.conjRight alloc)
  have geo := Proof.conjRight (Proof.conjRight info)
  have drawn := Proof.conjRight (Proof.conjRight both)
  have step := Proof.conjLeft drawn
  have registration := Proof.conjRight drawn
  have rows := Collect.pairRows (.conjLeft (.conjRight both)) (.conjRight cmd) step
  have grown := extendRows .counter j rows registration
  have top := keepTop (w := v) (q := q) step (.conjLeft info)
  have edge := keepBelow step (.conjRight (.conjRight (.conjRight geo)))
  have yes := certifyQ (r₀ := item k N log y src) (w := v) (.conjLeft top) (.conjRight top)
    edge (.conjLeft geo) (.conjLeft registration)
  exact .conjIntro (augment grown yes) (.conjRight (.conjRight registration))

def protectInPRA (j : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (.conj (awaiting .graph (j+1) init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
          (commands (j+1) init rest fallback (.var 12) (.var 11) (.var 4) (.var 2) (.var 1)))
        (protectedRows (j+1) init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 5) (.var 4) (.var 2) (.var 1)))))))))))))))) := by
  repeat apply Proof.allIntro
  apply Proof.impIntro
  exact protect j (issue j (takeGraph (vals := .var 3) (.conjLeft (.logical (.premise .zero))))
    (.conjRight (.logical (.premise .zero)))) (.conjRight (.logical (.premise .zero)))

end LocalPair
end Collect
end Permit
end Loaded
end SetBirth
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
