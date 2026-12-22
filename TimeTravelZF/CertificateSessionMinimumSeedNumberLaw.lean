import TimeTravelZF.CertificateSessionMinimumSeedNumberBridge
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open TreeScan.Travel.Agreement.ProofTree TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Ledger Lowering Track.Batch
open Replay Replay.SetReply Replay.SetReply.Ticket Replay.SetReply.Ticket.MobilePair
open Library.Partial (Walk.code)
open Cert.Vault.Correspondence (agreement)
open Path.Retain
open ProofTree.Context (owner equalEnv)
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b s log bound w x c labels tape i y v f g a z : Term n}
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open SetBirth.Loaded renaming valid → rowVerified
open SetBirth.Loaded.ArithmeticSeed renaming rows → rowSet, insert → addRow
variable {ctx xs cs : Term n}

open TreeScan.Library.Partial
open Inputs.Archive.Links.Cert.Vault
open TimeTravelZF.Inaccessible.Induction.Transfer (Literal.read)
variable {t r l h u o : Term n}

open Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
def lifted (k : Nat) (N table p b log labels tape w ctx xs cs i f g a : Term n) :=
  let x := Inputs.pick ctx xs f
  let c := Inputs.pick ctx cs f
  let val := DynamicNumber.value x i
  let cert := TreeScan.node (Cert.header (tagTerm 11 g) val w .zero) a .zero
  Formula.imp (agreement w (Env.extended true w i) f g)
    (.imp (bridge k N table p b log labels tape (owner c) (Env.extended true w i) f g x c a)
    (.imp (rowSet k N table p b log labels tape w ctx xs cs)
    (.imp (Travel.mem ctx f)
      (rowSet k N table p b log labels tape w (TreeScan.push (tagTerm 11 g) ctx)
        (TreeScan.push val xs) (TreeScan.push cert cs)))))

def law (k : Nat) (σ : Fin 15 → Term n) :=
  lifted k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9)
    (σ 10) (σ 11) (σ 12) (σ 13) (σ 14)

def prove (k : Nat) (σ : Fin 15 → Term n) : Proof [] (law k σ) :=
  .impIntro (.impIntro (.impIntro (.impIntro (extend
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

set_option linter.unusedSimpArgs false in
theorem lawSub (k : Nat) (σ : Fin 15 → Term n) :
    (law k Term.var).subst σ = law k σ := by
  simp only [law,lifted,bridge,base,Formula.subst,Term.subst]
  (subst_formulas rowSet Travel.mem rowVerified agreement)
  all_goals simp only [DynamicNumber.value,Env.extended,Env.packed,Env.obj,Env.nums,owner,
    Cert.header,Cert.details,Cert.pointer,TreeScan.node,hd,tl,Inputs.pick,Exit.pos,Env.get,tagTerm,
    Travel.pair,TreeScan.push,fst,snd,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
    numberSubst,Term.subst]
  all_goals rfl

def applyLaw {slot : Slot 2} (cap : Slot.formulaPeak (law k Term.var) < slot.arity)
    (σ : Fin 15 → Term n) : Procedure slot Δ (law k σ) := by
  have q := Procedure.fixed (slot := slot) (Γ := Δ) σ (prove k Term.var) cap
  rw [lawSub] at q
  exact q

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
