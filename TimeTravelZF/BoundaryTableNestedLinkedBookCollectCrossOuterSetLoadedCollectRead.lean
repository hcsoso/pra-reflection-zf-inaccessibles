import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectPages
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

open Annotation (consEq)

def shape (k : Nat) : Formula 4 := check k (.var 0) (.var 1) (.var 2) (.var 3)
def values (N u l w : Term n) : Fin 4 → Term n :=
  Fin.cases N (Fin.cases u (Fin.cases l (Fin.cases w Fin.elim0)))

theorem shapeFree (k : Nat) : QuantifierFree (shape k) := by
  repeat' first | apply QuantifierFree.imp | apply QuantifierFree.conj | apply QuantifierFree.eq

theorem shapeInst (k : Nat) (N u l w : Term n) :
    (shape k).subst (values N u l w) = check k N u l w := by
  simp only [shape,check,routeAt,which,domain,reserve,reservePair,
    Inputs.inRange,slotBound,pt,Env.get,tl,Return.tick,Command.atDot,Frame.fuel,controls,Internal.lower,
    inBoard,width,Pages.dotAt,Return.ordinary,dot,Grid.indices,down,History.numberSubst,
    Env.live,Env.peak,Env.obj,companions,mem,hd,pair,fst,snd,size,
    Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.numeral,
    Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl


def changeCheck (eN : Proof Δ (.eq N M)) (eu : Proof Δ (.eq u v))
    (el : Proof Δ (.eq l i)) (ew : Proof Δ (.eq w y))
    (old : Proof Δ (check k M v i y)) : Proof Δ (check k N u l w) := by
  rw [← shapeInst] at old ⊢
  have eq : Proof Δ (.eq (.app (Inputs.Test.code (shape k)) (values N u l w))
      (.app (Inputs.Test.code (shape k)) (values M v i y))) :=
    Proof.replaceArgs (.refl _) (consEq eN (consEq eu (consEq el (consEq ew (fun j => Fin.elim0 j)))))
  exact (Inputs.Test.correct _ (shapeFree k)).take
    (eq.eqTrans ((Inputs.Test.correct _ (shapeFree k)).give old))

def addressEq (t r : Term n) : Proof Δ (.eq (addressOf (Links.target t r)) (Annotation.left t)) := by
  have e := Proof.refl (Δ := Δ) (Links.target t r)
  have site := leftField (rightField (rightField e))
  exact leftField (rightField (rightField (rightField site)))

def useSaved (h : Proof Δ (PageTest.atSaved (program k) N z)) :
    Proof Δ (check k N (Shelf.saved z) (Annotation.left (note z)) (Annotation.frame (note z))) := by
  let t := note z
  let r := refAt (fst z)
  let a := Links.target t r
  have ok := (Inputs.Test.correct (Generate.triple N (Shelf.saved z) a) (free k)).take h
  rw [inst] at ok
  have frame := Proof.conjLeft (Store.fieldsAt (t := t) (r := r) (Proof.refl (Δ := Δ) a))
  exact changeCheck (.refl _) (.refl _) (addressEq _ _).symmEq frame.symmEq ok

def install (id₀ : Proof Δ (.eq (Env.get p (Saved.index (Links.target t r))) u))
    (h : Proof Δ (check k N u (Annotation.left t) (Annotation.frame t))) :
    Proof Δ (PageTest.atEntry (program k) N p (Links.target t r)) :=
  grant (changeCheck (.refl _) id₀ (addressEq t r)
    (.conjLeft (Store.fieldsAt (t := t) (r := r) (.refl _))) h)

def skip (notZero : Proof Δ (nonzeroTerm (addressOf a))) :
    Proof Δ (PageTest.atEntry (program k) N p a) :=
  grant (.impIntro (.absurd (.impElim (PRA.under _ notZero) assumeEq)))

def early {m₀ : Nat} (le : m₀ ≤ 6) (mode : Proof Δ (.eq (routeAt (Store.frameOf a)) (.numeral m₀))) :
    Proof Δ (PageTest.atEntry (program k) N p a) := by
  apply grant
  apply Proof.impIntro
  exact .conjIntro (.impIntro (.absurd (.impElim (Anchor.distinct m₀ 7 (by omega))
    ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq))))
    (.conjIntro (.impIntro (.absurd (.impElim (Anchor.distinct m₀ 8 (by omega))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq))))
    (.impIntro (.absurd (.impElim (Anchor.distinct m₀ 9 (by omega))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))))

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
