import TimeTravelZF.CertificateSessionMinimumContextPort
import TimeTravelZF.CertificateSessionMinimumSeedProposalFrame

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open ScanTable.FixedLookup.NumberGate (args)


open ScanTable.FixedLookup
namespace Switch

variable {q item previous extra leaf rest : Program 3} {c : Call n}

def key (q item : Program 3) :=
  Inputs.Test.code (TreeScan.enabled item q (.var (n := 2) 0) (.var 1))

def hit (q item : Program 3) (u : Term n) :=
  TreeScan.enabled item q (Read.subject u) (Read.context u)

def body (q extra tests : Program 3) (x g : Term n) :=
  Formula.conj (TreeScan.enabled tests q x g) (TreeScan.enabled extra q x g).neg

def active (q extra tests : Program 3) :=
  Inputs.Test.code (body q extra tests (.var (n := 2) 0) (.var 1))

def choose (q item leaf rest : Program 3) :=
  Program.ifOne (Menu.test (key q item)) leaf rest

theorem plain (q tests : Program 3) (x g : Term n) :
    QuantifierFree (TreeScan.enabled tests q x g) :=
  .conj (.eq _ _) (.eq _ _)

theorem close (q tests : Program 3) (u : Term n) :
    (TreeScan.enabled tests q (.var 0) (.var 1)).subst (args u) = hit q tests u := by
  simp only [hit,TreeScan.enabled,branchValue,TreeScan.ctx,TreeScan.fields,TreeScan.lhs,
    TreeScan.rhs,Script.Scan.hd,Script.Scan.tl,Formula.subst,Term.subst_ternary,
    Term.subst_unary,Term.subst_one,Term.subst]
  rfl

def detect (gt : 3 < slot.arity) (q tests : Program 3) (u : Term n) :
    Procedure slot Δ (.conj (.imp (hit q tests u) (fires (key q tests) u))
      (.imp (fires (key q tests) u) (hit q tests u))) := by
  have e := Gates.reflect (Δ := Δ) gt (args u) _
    (Inputs.Test.plainOf (plain q tests (.var 0) (.var 1)))
  rw [close] at e
  exact e

def reflect (gt : 3 < slot.arity) (q extra tests : Program 3) (u : Term n) :
    let X := Formula.conj (hit q tests u) (hit q extra u).neg
    let Y := fires (active q extra tests) u
    Procedure slot Δ (.conj (.imp X Y) (.imp Y X)) := by
  have free : QuantifierFree (body q extra tests (.var (n := 2) 0) (.var 1)) :=
    .conj (plain _ _ _ _) (.imp (plain _ _ _ _) .falsum)
  have e := Gates.reflect (Δ := Δ) gt (args u) _ (Inputs.Test.plainOf free)
  simp only [body,Formula.neg,Formula.subst,close] at e
  exact e

def base (gt : 3 < slot.arity) (c : Call n) (q extra rest : Program 3) :
    Procedure slot Δ (c.rejects (active q extra extra) rest) := by
  let p := active q extra extra
  let Γ := fires p c.u :: c.returns rest :: Δ
  have bad := (reflect (Δ := Γ) gt q extra extra c.u).conjRight.impElim (.logical (.premise .zero))
  exact .impIntro (toGate gt (.impIntro (bad.conjRight.impElim bad.conjLeft)))

def remove (gt : 3 < slot.arity) (q extra item previous : Program 3) (u : Term n) :
    Procedure slot Δ (.imp (fires (active q extra (eitherP item previous)) u)
      (.imp (fires (key q item) u).neg (fires (active q extra previous) u))) := by
  let Γ := (fires (key q item) u).neg :: fires (active q extra (eitherP item previous)) u :: Δ
  have h := (reflect (Δ := Γ) gt q extra (eitherP item previous) u).conjRight.impElim
    (.logical (.premise (.succ .zero)))
  have no : Procedure slot Γ (hit q item u).neg :=
    .impIntro (.impElim (.logical (.premise (.succ .zero)))
      ((detect gt q item u).conjLeft.impElim (.logical (.premise .zero))))
  exact .impIntro (.impIntro ((reflect gt q extra previous u).conjLeft.impElim
    (join gt (Prune.peel gt no h.conjLeft) h.conjRight)))

def step (room : MenuRoom slot) (c : Call n) (q extra item previous leaf rest : Program 3) :
    Procedure slot Δ (.imp (c.rejects (key q item) leaf)
      (.imp (c.rejects (active q extra previous) rest)
        (c.rejects (active q extra (eitherP item previous)) (choose q item leaf rest)))) := by
  let gt := room.wide
  let p := key q item
  let r := active q extra previous
  let h := active q extra (eitherP item previous)
  let Γ := fires h c.u :: c.returns (choose q item leaf rest) ::
    c.rejects r rest :: c.rejects p leaf :: Δ
  refine .impIntro (.impIntro (.impIntro (toGate gt (.impIntro ?_))))
  refine Service.byCases (A := fires p c.u) gt (.impIntro ?_) (.impIntro ?_)
  · let Ξ := fires p c.u :: Γ
    have on : Procedure slot Ξ (fires p c.u) := .logical (.premise .zero)
    have f := (c.follow room p leaf rest).conjLeft.impElim on
    have l : Procedure slot Ξ (c.rejects p leaf) :=
      .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
    exact (quiet gt (l.impElim (.chainEq gt (.logical (.premise (.succ (.succ .zero)))) f))).impElim on
  · let Ξ := (fires p c.u).neg :: Γ
    have no : Procedure slot Ξ (fires p c.u).neg := .logical (.premise .zero)
    have g := (c.follow room p leaf rest).conjRight.impElim no
    have l : Procedure slot Ξ (c.rejects r rest) :=
      .logical (.premise (.succ (.succ (.succ .zero))))
    have on := ((remove gt q extra item previous c.u).impElim
      (.logical (.premise (.succ .zero)))).impElim no
    exact (quiet gt (l.impElim (.chainEq gt (.logical (.premise (.succ (.succ .zero)))) g))).impElim on

def denied (gt : 3 < slot.arity) (q extra tests : Program 3) (u : Term n) :
    Procedure slot Δ (.imp (off (active q extra tests) u)
      (.imp (hit q extra u).neg (hit q tests u).neg)) := by
  let Γ := hit q tests u :: (hit q extra u).neg :: off (active q extra tests) u :: Δ
  have e := (reflect (Δ := Γ) gt q extra tests u).conjLeft.impElim
    (join gt (.logical (.premise .zero)) (.logical (.premise (.succ .zero))))
  exact .impIntro (.impIntro (.impIntro ((quiet gt
    (.logical (.premise (.succ (.succ .zero))))).impElim e)))

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
