import TimeTravelZF.CertificateSessionMinimumLimitTwo
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 95000
set_option pp.maxSteps 70
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Template (HistoryRow)
open ScannerCode (fixedP)
open Slot.compiled (three fixed)


open Mode.Screen
open Slot.compiled (less)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

open Slot.compiled (siteInput siteIndex)
open Slot (termPeak)


open Template.Bundle (Family)
open Template (pairMove)
open Inaccessible.Induction
open FamilyCode (inspectAtomOk inner)

open Template.Bundle (Acts)
open Pattern (extend)
open Walk (Action)


open Launch.BankSeed.Numerals.Batch
open Template.Boot (initialTape)
open TreeScan.Travel (fst snd)

def firstArgs (k : Nat) (c a : Term n) := initialTape k (Launch.root k c a)

theorem firstSub (ρ : Fin n → Term m) (c a : Term n) :
    (firstArgs k c a).subst ρ = firstArgs k (c.subst ρ) (a.subst ρ) := by
  simp only [firstArgs,initialTape,Mixed.now,History.Generate.decode,Mixed.reg,fst,snd,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Restart.Cutoff.rootSub]

def startPattern (k : Nat) : Fin 4 → Term 3 :=
  Fin.cases (firstArgs k (.var 1) (.var 0)) Term.var

def startSlots := Pattern.plug (z.initialSlots k) (startPattern k)

def startValid : Template.Standard.Admissible hypotheses (z.startSlots k) width :=
  (Template.Root.arguments k width z.symbol).plug (startPattern k)

def firstTapeMatch :
    Proof hypotheses (.eq
      (Pattern.expr (extend (Template.Root.pair k width z.symbol) 0)
        (firstArgs k (.var 1) (.var 2)))
      (z.startSlots k 1 0)) := by
  let l : Fin 2 → Term 3 := Fin.cases (.var 1) (Fin.cases (.var 2) Fin.elim0)
  let r : Fin 2 → Term 3 := Fin.cases (.var 1) (Fin.cases (.var 0) Fin.elim0)
  let F := firstArgs k (.var (n := 2) 0) (.var 1)
  have a : firstArgs k (.var 1) (.var 2) = F.subst l := (firstSub k l (.var (n := 2) 0) (.var 1)).symm
  have b : firstArgs k (.var 1) (.var 0) = F.subst r := (firstSub k r (.var (n := 2) 0) (.var 1)).symm
  change Proof hypotheses (.eq _ (Pattern.expr (z.initialSlots k 1) (firstArgs k (.var 1) (.var 0))))
  rw [a,b,exprSub,exprSub]
  apply exprAgreement
  intro i
  exact Fin.cases (.refl _) (Fin.cases (.refl _) (fun j => Fin.elim0 j)) i

def firstEdgeMatch :
    Proof hypotheses (.eq (z.predecessor k)
      ((Family.plain (Δ := hypotheses) (Family.transition k)).code (extend (z.startSlots k)))) :=
  pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (z.firstTapeMatch k) (.refl _))))) (.refl _)

open Parameter.Procedure (budget subBudget)
def firstBudgetMatch :
    Proof hypotheses (.eq
      (Pattern.expr (extend (Template.Root.later k width z.symbol 0) 0)
        (Template.Root.priceAt k (.var 1) (.var 2)))
      (Pattern.expr (extend (z.startSlots k) 0) (budget k (.var 2) (.var 3)))) := by
  let src : Fin 2 → Term 3 := Fin.cases (.var 2) (Fin.cases (.var 1) Fin.elim0)
  have l : Template.Root.priceAt k (.var 1) (.var 2) =
      (budget k (.var (n := 2) 0) (.var 1)).subst src :=
    (subBudget src k (.var 0) (.var 1)).symm
  have r : budget k (.var 2) (.var 3) =
      (budget k (.var (n := 2) 0) (.var 1)).subst chooseInput :=
    (subBudget chooseInput k (.var 0) (.var 1)).symm
  rw [l,r,exprSub,exprSub]
  apply exprAgreement
  intro i
  exact Fin.cases (.refl _) (Fin.cases (.refl _) (fun j => Fin.elim0 j)) i

def firstLegalMatch :
    Proof hypotheses (.eq (Template.Root.rawLegal k width z.symbol 0 (language k).legal)
      ((Family.plain (Δ := hypotheses) (Family.legalNext k)).code (extend (z.startSlots k)))) :=
  pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (z.firstBudgetMatch k) (.refl _))))) (.refl _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
