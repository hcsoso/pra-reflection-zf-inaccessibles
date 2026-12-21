import TimeTravelZF.CertificateReplyPersistence
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower
variable {G : Site n} {T : Signed.Formula}
open Deduction.Permanent
open Track.Batch (noteAt refAt images)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Aux.Replay (sourceGrade)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TreeScan.Travel.Grid
open Merge.Reserve.History.Generate.Command

namespace Runtime
variable {r : Slot n} {v j : Term n}

open PRA.Specialize
open Provenance (subRise)
variable {m : Nat} {h t : Term n}


set_option maxHeartbeats 1200000

def rooted (k : Nat) (N tab p b log w f x c : Term n) :=
  Nested.archived k N tab p b log (size log) w f x c

def future (k : Nat) (N tab p b log w f x c : Term n) :=
  Formula.all (.imp (extendsLog (rise log) (.var 0))
    (rooted k (rise N) (rise tab) (rise p) (rise b) (.var 0) (rise w) (rise f) (rise x) (rise c)))

theorem subRoot (σ : Fin n → Term m) (k : Nat) (N tab p b log w f x c : Term n) :
    (rooted k N tab p b log w f x c).subst σ =
      rooted k (N.subst σ) (tab.subst σ) (p.subst σ) (b.subst σ) (log.subst σ)
        (w.subst σ) (f.subst σ) (x.subst σ) (c.subst σ) := by
  unfold rooted
  subst_formulas Nested.archived Travel.size

theorem subFuture (σ : Fin n → Term m) (k : Nat) (N tab p b log w f x c : Term n) :
    (future k N tab p b log w f x c).subst σ =
      future k (N.subst σ) (tab.subst σ) (p.subst σ) (b.subst σ) (log.subst σ)
        (w.subst σ) (f.subst σ) (x.subst σ) (c.subst σ) := by
  change Formula.all (.imp ((extendsLog (rise log) (.var 0)).subst (lift σ))
    ((rooted k (rise N) (rise tab) (rise p) (rise b) (.var 0) (rise w) (rise f)
      (rise x) (rise c)).subst (lift σ))) = _
  rw [subExtension,subRoot]
  simp only [subRise]
  rfl

theorem liftFuture (k : Nat) (N tab p b log w f x c : Term n) :
    (future k N tab p b log w f x c).weaken =
      future k (rise N) (rise tab) (rise p) (rise b) (rise log)
        (rise w) (rise f) (rise x) (rise c) := by
  unfold Formula.weaken rise
  rw [← Formula.subst_var ((_ : Formula n).rename _), Formula.subst_rename,subFuture]
  simp only [← Term.subst_rename,Term.subst_var]

def realize (r : Proof Δ (future k N tab p b log w f x c)) (e : Proof Δ (extendsLog log h)) :
    Proof Δ (rooted k N tab p b h w f x c) := by
  have a := Proof.allElim h r
  simp only [Formula.instantiate,Formula.subst,subExtension,subRoot,dropRise,Term.subst,
    Fin.cases_zero] at a
  exact a.impElim e

def liftTree (r : Proof Δ (future k N tab p b log w f x c)) :
    Proof (Δ.map Formula.weaken) (future k (rise N) (rise tab) (rise p) (rise b) (rise log)
      (rise w) (rise f) (rise x) (rise c)) := by
  rw [← liftFuture]
  exact Provenance.Frozen.Registers.liftProof r

def liftLog (r : Proof Δ (extendsLog g h)) :
    Proof (Δ.map Formula.weaken) (extendsLog (rise g) (rise h)) := by
  have e := Provenance.Frozen.Registers.liftProof r
  unfold Formula.weaken at e
  rw [← Formula.subst_var ((_ : Formula n).rename _), Formula.subst_rename,subExtension] at e
  simp only [← Term.subst_rename,Term.subst_var] at e
  exact e

def advance (r : Proof Δ (future k N tab p b log w f x c)) (e : Proof Δ (extendsLog log h)) :
    Proof Δ (future k N tab p b h w f x c) := by
  refine .allIntro (.impIntro ?_)
  exact realize (PRA.under _ (liftTree r)) (chain (PRA.under _ (liftLog e)) (.logical (.premise .zero)))

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge