import TimeTravelZF.CertificateReplyEmit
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


def keep (g h a : Term n) := Formula.imp (Travel.slot g (fst a) (snd a))
  (Travel.slot h (fst a) (snd a))
def retained (g h : Term n) := Formula.all (keep (rise g) (rise h) (.var 0))
def extendsLog (g h : Term n) :=
  Formula.conj (Internal.lower (size h) (size g)) (retained g h)

theorem subKeep (σ : Fin n → Term m) (g h a : Term n) :
    (keep g h a).subst σ = keep (g.subst σ) (h.subst σ) (a.subst σ) := by
  simp only [keep,Travel.slot,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary]

theorem subRetained (σ : Fin n → Term m) (g h : Term n) :
    (retained g h).subst σ = retained (g.subst σ) (h.subst σ) := by
  change Formula.all ((keep (rise g) (rise h) (.var 0)).subst (lift σ)) = _
  rw [subKeep,subRise,subRise]
  rfl

theorem subExtension (σ : Fin n → Term m) (g h : Term n) :
    (extendsLog g h).subst σ = extendsLog (g.subst σ) (h.subst σ) := by
  simp only [extendsLog,Internal.lower,size,Formula.subst,subRetained,Term.subst_binary,
    Term.subst_unary]

theorem liftRetained (g h : Term n) :
    (retained g h).weaken = retained (rise g) (rise h) := by
  unfold Formula.weaken rise
  rw [← Formula.subst_var ((_ : Formula n).rename _), Formula.subst_rename,subRetained]
  simp only [← Term.subst_rename,Term.subst_var]

def specialize (p : Proof Δ (retained g h)) (a : Term n) : Proof Δ (keep g h a) := by
  have e := Proof.allElim a p
  simp only [Formula.instantiate,subKeep,dropRise,Term.subst,Fin.cases_zero] at e
  exact e

def transferSlot (p : Proof Δ (extendsLog g h)) (q : Proof Δ (Travel.slot g a b)) :
    Proof Δ (Travel.slot h a b) := by
  let d := Travel.pair a b
  have e := specialize p.conjRight d
  have l := pairFields.left (Γ := Δ) a b
  have r := pairFields.right (Γ := Δ) a b
  have old := (mapTwo Lists.lookup (.refl g) l).eqTrans (q.eqTrans (mapOne .succ r.symmEq))
  exact (mapTwo Lists.lookup (.refl h) l.symmEq).eqTrans ((e.impElim old).eqTrans (mapOne .succ r))

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge