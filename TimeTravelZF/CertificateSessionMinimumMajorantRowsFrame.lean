import TimeTravelZF.CertificateSessionMinimumMajorantRowsStep
import TimeTravelZF.CertificateSessionMinimumMajorantRowsEntry
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace LiftRows
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Replay.SetReply.Ticket.MobilePair
open Vault.Lower Path.Retain
open Arithmetic.Certificate (term)
attribute [local irreducible] Arithmetic.Certificate.term


structure Frame (n : Nat) where
  y : Term n
  v : Term n
  x : Term n
  c : Term n
  N : Term n
  p : Term n
  s : Term n
  log : Term n
  labels : Term n
  tape : Term n
  bound : Term n

namespace Frame
variable (w : Frame n)
def l := { w with x := lhs w.x, c := lhs w.c }
def r := { w with x := rhs w.x, c := rhs w.c }
def bind (b : Bool) := { w with y := Env.extended b w.y (lhs w.x), v := Env.extended b w.v (lhs w.x), x := rhs w.x, c := lhs w.c }
def cost := max (Arithmetic.Certificate.term w.y) (max (Arithmetic.Certificate.term w.v) (max (Arithmetic.Certificate.term w.x) (max (Arithmetic.Certificate.term w.c) (max (Arithmetic.Certificate.term w.N) (max (Arithmetic.Certificate.term w.p) (max (Arithmetic.Certificate.term w.s) (max (Arithmetic.Certificate.term w.log) (max (Arithmetic.Certificate.term w.labels) (max (Arithmetic.Certificate.term w.tape) (max (Arithmetic.Certificate.term w.bound) (0)))))))))))
end Frame

def claim (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame n)
    (src dst tree : Term n) :=
  Formula.conj
    (.imp (Check.Cells.tree G w.s w.y src w.x w.c)
      (Check.Cells.tree G w.s w.v dst w.x tree))
    (.imp (.eq (Env.obj w.y) (Env.obj w.v))
      (.imp (Parametric.valid ρ w.N w.p w.s w.log w.y src w.x w.c)
        (.imp (MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c)
          (MobilePair.Tree.ok k w.labels w.tape w.bound w.s tree))))

def result (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (A : Aux.F)
    (σ : Nat → Aux.Num) (w : Frame n) :=
  claim G k ρ w (val (form (A.substN σ))) (val (form A)) (NumericLift.rebuild A w.v w.x w.c)

def build (w : Frame n) (dst a b : Term n) :=
  TreeScan.node (Cert.header dst w.x w.v (Cert.pointer w.c)) a b

def fork (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame n)
    (src dst sl dl sr dr a b : Term n) :=
  Formula.imp (.eq src (joinCode 9 sl sr)) (.imp (.eq dst (joinCode 9 dl dr))
    (.imp (claim G k ρ w.l sl dl a) (.imp (claim G k ρ w.r sr dr b)
      (claim G k ρ w src dst (build w dst a b)))))

def forkProof (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame n)
    (src dst sl dl sr dr a b : Term n) : Proof [] (fork G k ρ w src dst sl dl sr dr a b) := by
  let H := [claim G k ρ w.r sr dr b,claim G k ρ w.l sl dl a,
    Formula.eq dst (joinCode 9 dl dr),.eq src (joinCode 9 sl sr)]
  refine .impIntro (.impIntro (.impIntro (.impIntro (.conjIntro (.impIntro ?_)
    (.impIntro (.impIntro (.impIntro ?_)))))))
  · let Δ := Check.Cells.tree G w.s w.y src w.x w.c :: H
    have e : Proof Δ (.eq src (joinCode 9 sl sr)) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
    have d : Proof Δ (.eq dst (joinCode 9 dl dr)) := .logical (.premise (.succ (.succ (.succ .zero))))
    have old : Proof Δ (Check.Cells.tree G w.s w.y src w.x w.c) := .logical (.premise .zero)
    have kids := Parametric.split (Parametric.relabel (.refl _) e (.refl _) old)
    have L : Proof Δ (claim G k ρ w.l sl dl a) := .logical (.premise (.succ (.succ .zero)))
    have R : Proof Δ (claim G k ρ w.r sr dr b) := .logical (.premise (.succ .zero))
    have l := L.conjLeft.impElim (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
    have r := R.conjLeft.impElim (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
    exact castGuard (G := G) d (.conjLeft kids) (TagReturn.combine (k := G) (Cert.pointer w.c) l r)
  · let Δ := MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c ::
      Parametric.valid ρ w.N w.p w.s w.log w.y src w.x w.c :: Formula.eq (Env.obj w.y) (Env.obj w.v) :: H
    have e : Proof Δ (.eq src (joinCode 9 sl sr)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    have d : Proof Δ (.eq dst (joinCode 9 dl dr)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
    have old : Proof Δ (Parametric.valid ρ w.N w.p w.s w.log w.y src w.x w.c) := .logical (.premise (.succ .zero))
    have ok : Proof Δ (MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c) := .logical (.premise .zero)
    have obj : Proof Δ (.eq (Env.obj w.y) (Env.obj w.v)) := .logical (.premise (.succ (.succ .zero)))
    have L : Proof Δ (claim G k ρ w.l sl dl a) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
    have R : Proof Δ (claim G k ρ w.r sr dr b) := .logical (.premise (.succ (.succ (.succ .zero))))
    have tree := Parametric.relabel (.refl _) e (.refl _) old
    have kids := Proof.conjRight (Parametric.split tree)
    have both := Proof.impElim (.conjLeft (.conjRight (MobilePair.Tree.read tree ok))) (headEq _ _)
    have l := ((L.conjRight.impElim obj).impElim (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids))).impElim (.conjLeft both)
    have r := ((R.conjRight.impElim obj).impElim (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))).impElim (.conjRight both)
    exact MobilePair.Tree.make _ _ (.conjIntro (inactiveAt (j := 1) d (by decide))
      (.conjIntro (.impIntro (PRA.under _ (.conjIntro l r)))
        (.conjIntro (inactiveAt d (by decide)) (inactiveAt d (by decide)))))

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
