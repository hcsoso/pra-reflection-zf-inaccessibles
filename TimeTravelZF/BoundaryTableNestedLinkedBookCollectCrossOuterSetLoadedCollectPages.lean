import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedPageReturn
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

def domain (k : Nat) (u w : Term n) :=
  let a := pt w .zero
  let j := pt w .one
  Formula.conj (Internal.lower (Frame.fuel u) (.numeral 3))
    (.conj (Inputs.inRange (Env.obj w) .one)
    (.conj (slotBound k j)
    (.conj (inBoard k u a) (mem (down u) (pair a j)))))

def reservePair (k : Nat) (N u a j r q h : Term n) :=
  Formula.conj (inBoard k u a)
    (.conj (Pages.dotAt k u N j r h .one)
    (.conj (Pages.dotAt k u N j q (.unary .succ h) .one)
    (.conj (mem (companions u) (pair r q)) (mem (down u) (pair a r)))))

def reserve (k : Nat) (N u w : Term n) :=
  let q := pt w .zero
  let r := Term.unary .pred q
  let a := pt w (.numeral 2)
  let j := pt w (.numeral 3)
  Formula.conj (Internal.lower (Frame.fuel u) .one)
    (.conj (Inputs.inRange (Env.obj w) (.numeral 3))
    (.conj (slotBound k j)
    (.conj (.eq q (.unary .succ r))
    (.conj (Env.live r (tl (Env.obj w)))
      (reservePair k N u a j r q (Return.tick (Command.atDot k u r)))))))

def routeAt (w : Term n) := Term.ternary .ifZero (which w) (fst w) (which w)
def addressOf (a : Term n) := fst (snd (snd (snd (fst (snd (snd a))))))

def check (k : Nat) (N u l w : Term n) :=
  Formula.imp (.eq l .zero)
    (.conj (.imp (.eq (routeAt w) (.numeral 7)) (.conj (Internal.lower (Frame.fuel u) (.numeral 4)) (Env.live (width k u) (Env.obj w))))
    (.conj (.imp (.eq (routeAt w) (.numeral 8)) (.conj (domain k u w) (Env.live (width k u) (Env.obj w))))
      (.imp (.eq (routeAt w) (.numeral 9)) (reserve k N u w))))

def schema (k : Nat) : Formula 3 :=
  check k (.var 0) (.var 1) (addressOf (.var 2)) (Store.frameOf (.var 2))

def program (k : Nat) : Program 3 := Inputs.Test.code (schema k)

theorem free (k : Nat) : QuantifierFree (schema k) := by
  repeat' first | apply QuantifierFree.imp | apply QuantifierFree.conj | apply QuantifierFree.eq

theorem inst (k : Nat) (N u a : Term n) :
    (schema k).subst (Generate.triple N u a) = check k N u (addressOf a) (Store.frameOf a) := by
  simp only [schema,check,addressOf,Store.frameOf,routeAt,which,domain,reserve,reservePair,
    Inputs.inRange,slotBound,pt,Env.get,tl,Return.tick,Command.atDot,Frame.fuel,controls,Internal.lower,
    inBoard,width,Pages.dotAt,Return.ordinary,dot,Grid.indices,down,History.numberSubst,
    Env.live,Env.peak,Env.obj,companions,mem,hd,pair,fst,snd,size,
    Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.numeral,
    Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def grant (h : Proof Δ (check k N (Env.get p (Saved.index a)) (addressOf a) (Store.frameOf a))) :
    Proof Δ (PageTest.atEntry (program k) N p a) := by
  rw [← inst] at h
  exact (Inputs.Test.correct _ (free k)).give h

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
