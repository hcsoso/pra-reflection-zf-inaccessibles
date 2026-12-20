import TimeTravelZF.BoundaryTIProvenanceFrozenScan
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
namespace Frozen
variable {P : Formula 1} {base : Term n}

def carry (ok : Proof Δ (scan test base g)) (old : Proof Δ (Stored.valid P base))
    (ordinary : ∀ {Γ : List (Formula (n+1))} {z : Term (n+1)},
      Proof Γ (prior test z) → Proof Γ (Stored.check P z)) :
    Proof Δ (Stored.valid P g) := by
  have law : Proof Δ (.imp (scan test base g) (.imp (Stored.valid P base) (Stored.valid P g))) := by
    refine .impIntro (.impIntro (.allIntro (.impIntro ?_)))
    let Ξ := mem (rise g) (.var 0) :: (Stored.valid P base :: scan test base g :: Δ).map Formula.weaken
    have src : Proof Ξ (Stored.valid P base).weaken := .logical (.premise (.succ .zero))
    have scan₀ : Proof Ξ (scan test base g).weaken := .logical (.premise (.succ (.succ .zero)))
    rw [Stored.wkValid] at src
    simp only [scan,Entries.allAt,Inputs.passes,Inputs.bad,Travel.size,Travel.pair,Formula.weaken,
      Formula.rename,Term.rename_binary,Term.rename_unary,Term.rename_zero] at scan₀
    have hit : Proof Ξ (mem (rise g) (.var 0)) := assumeEq
    refine TreeScan.Orient.split (prior test (.var 0)) (ordinary (.logical (.premise .zero))) ?_
    exact Stored.get (PRA.under _ src) (lookup (test := test) (g := rise g) (PRA.under _ scan₀) (PRA.under _ hit)
      (.logical (.premise .zero)))
  exact .impElim (.impElim law ok) old

def preserve (ok : Proof Δ (scan test base g))
    (truth : Proof Δ (intact test T base)) (funds : Proof Δ (solvent test base)) :
    Proof Δ (.conj (intact test T g) (solvent test g)) := by
  refine .conjIntro (carry ok truth ?_) (carry ok funds ?_)
  · intro Γ z h
    rw [atRow]
    exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h)))
  · intro Γ z h
    rw [atBalance]
    exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h)))

end Frozen

end TimeTravelZF.Inaccessible.Induction.Provenance
