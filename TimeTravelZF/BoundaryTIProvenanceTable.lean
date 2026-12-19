import TimeTravelZF.BoundaryTIProvenanceClaim
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
def key (z : Term n) := hd (fst (frameOf z))

def condition (z : Term n) (e : Answers.Entry) :=
  if e.sign then Formula.falsum else claim e.body z

def prior (test : Program 1) (z : Term n) := Formula.eq (.binary (oldTest test) z .zero) .one

def saved (T : Signed.Formula) (z : Term n) :=
  Answers.lookup (key z) (condition z) 10 (Answers.table T)

def row (test : Program 1) (T : Signed.Formula) : Formula 1 :=
  .imp (prior test (.var 0)).neg (saved T (.var 0))

def intact (test : Program 1) (T : Signed.Formula) (g : Term n) :=
  Stored.valid (row test T) g

theorem subCondition (σ : Fin n → Term m) (z : Term n) (e : Answers.Entry) :
    (condition z e).subst σ = condition (z.subst σ) e := by
  unfold condition
  split
  · rfl
  · exact substClaim _ _ _

theorem atRow (test : Program 1) (T : Signed.Formula) (z : Term n) :
    Stored.check (row test T) z = .imp (prior test z).neg (saved T z) := by
  simp only [Stored.check,row,prior,Formula.neg,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst_zero,saved,Stored.substLookup,subCondition,key,hd,
    fst,snd,frameOf,Term.subst_unary,Term.subst]

def importRows (T : Signed.Formula) (old : Proof Δ (oldSites test g)) :
    Proof Δ (intact test T g) := by
  refine fromScan old ?_
  intro Γ x h
  rw [atRow]
  exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h)))

def ordinary (old : Proof Δ (intact test T g)) (ok : Proof Δ (prior test z)) :
    Proof Δ (intact test T (Travel.snoc g z)) := by
  refine append ?_ old
  rw [atRow]
  exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ ok)))

def arithmetic (pos : Occurs T i A) (old : Proof Δ (intact test T g))
    (tag : Proof Δ (.eq (key z) (.numeral (10+(i+1)))))
    (ok : Proof Δ (claim A z)) : Proof Δ (intact test T (Travel.snoc g z)) := by
  refine append ?_ old
  rw [atRow]
  exact .impIntro (PRA.under _ (includeRow (P := condition z) (Witness.PositionNegative pos) tag ok))

def retrieve (pos : Occurs T i A) (old : Proof Δ (intact test T g))
    (hit : Proof Δ (mem g z)) (miss : Proof Δ (prior test z).neg)
    (tag : Proof Δ (.eq (key z) (.numeral (10+(i+1))))) :
    Proof Δ (claim A z) := by
  have h := Stored.get old hit
  rw [atRow] at h
  exact readRow (P := condition z) (Witness.PositionNegative pos) tag (.impElim h miss)

end TimeTravelZF.Inaccessible.Induction.Provenance
