import TimeTravelZF.CertificateSessionMinimumSeedNumberBind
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

open Cert (header pointer)
open ObjectLift
open Vault.Lower (castGuard)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected

open Cert.Vault.Special ObjectWalk
open Travel.Birth Travel.Anchor

open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize (atomShape)
open Ledger.Physical (atFrame)
open Reindex Exit
variable {j : Nat}

open Arithmetic.Certificate.NumberBind
open Numerical (Preserves)
namespace Safety

def args (f g : Term n) : Fin 2 → Term n := Fin.cases f (Fin.cases g Fin.elim0)

def clause (f g z r t q u : Term n) :=
  Formula.imp (Internal.lower r z) (.imp (Internal.lower t f) (.imp (Internal.lower q g)
    (.imp (ObjectWalk.check z r f t u) (ObjectWalk.check z r g q u))))

def schema : Formula 7 := clause (.var 5) (.var 6) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)

def safe (f g : Term n) := Arithmetic.Certificate.NumberBind.close 5 schema (args f g)

theorem sub {m : Nat} (σ : Fin n → Term m) :
    (safe f g).subst σ = safe (f.subst σ) (g.subst σ) := by
  rw [safe,natural,safe]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

theorem weak : (safe f g).weaken = safe (rise f) (rise g) := by
  rw [Formula.weaken,← Formula.subst_var ((safe f g).rename Fin.succ),Formula.subst_rename,sub]
  unfold rise
  have e (x : Term n) : x.subst (Term.var ∘ Fin.succ) = x.rename Fin.succ := by
    rw [← Term.subst_var (x.rename Fin.succ),Term.subst_rename]
  rw [e,e]

theorem subSchema (σ : Fin 7 → Term n) :
    schema.subst σ = clause (σ 5) (σ 6) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [schema,clause,Internal.lower,ObjectWalk.check,ObjectWalk.addr,Travel.pair,
    Formula.subst,Term.subst_binary,Term.subst_one,Term.subst]

def run (p : Proof Δ (safe f g)) : Preserves Δ f g := by
  intro z r t q u hz hf hg old
  have a := Arithmetic.Certificate.NumberBind.take z (d := 4) p
  have b := Arithmetic.Certificate.NumberBind.take r (d := 3) a
  have c := Arithmetic.Certificate.NumberBind.take t (d := 2) b
  have d := Arithmetic.Certificate.NumberBind.take q (d := 1) c
  have e := Arithmetic.Certificate.NumberBind.take u (d := 0) d
  have ww := subSchema (Fin.cases u (Fin.cases q (Fin.cases t (Fin.cases r (Fin.cases z (args f g))))))
  have v : Proof Δ (clause f g z r t q u) := ww ▸ e
  exact (((v.impElim hz).impElim hf).impElim hg).impElim old

def raised (x : Term n) := rise (rise (rise (rise (rise x))))

def up (p : Proof Δ (safe f g)) : Proof (up5 Δ) (safe (raised f) (raised g)) := by
  have a := liftProof (liftProof (liftProof (liftProof (liftProof p))))
  simp only [weak] at a
  exact a

def layer (f g : Term n) (Γ : List (Formula n)) (z r t q u : Term n) :=
  ObjectWalk.check z r f t u :: Internal.lower q g :: Internal.lower t f :: Internal.lower r z :: Γ

def build (h : Preserves (layer (raised f) (raised g) (up5 Δ) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) (raised f) (raised g)) :
    Proof Δ (safe f g) := by
  refine .allIntro (.allIntro (.allIntro (.allIntro (.allIntro ?_))))
  have ww := subSchema (rise5 (args f g))
  change Proof (up5 Δ) (schema.subst (rise5 (args f g)))
  rw [ww]
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (h (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))))))

end Safety
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Migration
