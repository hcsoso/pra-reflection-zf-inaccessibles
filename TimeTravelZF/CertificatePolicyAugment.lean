import TimeTravelZF.CertificatePolicyInputs
import TimeTravelZF.CertificatePolicySites

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping Coding PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Template (Row HistoryRow Ambient)
open FamilyCode (inner)
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (g : Term 2)

def siteCode := JournalCode.sites (Layout.slotsFor k z.input) (RootCode.gate g) (.var 10)

def siteOk : Proof hypotheses (well (inner width) (z.siteCode k g)) :=
  JournalCode.sitesOk (Layout.slotsOk k (RootCode.rootOk _ _)) (RootCode.gateOk g) (.var 10)

theorem siteEval {ρ : Fin 2 → Nat} {test : Program 1}
    (h : Pattern.eval ρ g = program test) :
    Pattern.eval ρ (z.siteCode k g) =
      Pattern.eval ρ (z.localForm k (oldSites test (.var 10))) :=
  JournalCode.sitesEval (RootCode.gateEval ρ h) (Layout.slotsFor k z.input) (.var 10)

def augmented : Fields := ⟨z.symbol,z.test,Assembly.conj z.journal (z.siteCode k g)⟩

def bothOk : Proof hypotheses (well (inner width) (z.augmented k g).log) :=
  andOk (RootCode.recordOk _ _) (z.siteOk k g)

def splitLog : (z.augmented k g).Fact k (Assembly.conj z.journal (z.siteCode k g)) :=
  ((z.augmented k g).journalProof k).cast (RootCode.yes (z.augmented k g).log bottom (z.bothOk k g))

def extraProof : (z.augmented k g).Fact k (z.siteCode k g) :=
  (z.splitLog k g).right (((z.augmented k g).opened k).valid 0) (z.siteOk k g)

def originalProof : (z.augmented k g).Fact k z.journal :=
  (z.splitLog k g).left (((z.augmented k g).opened k).valid 0) (RootCode.recordOk _ _)

def saveLog {c : Term 2} (ctx : Proof hypotheses (envOk (inner width) c))
    (file : Row hypotheses (inner width) c z.journal)
    (sites : Row hypotheses (inner width) c (z.siteCode k g)) :
    Row hypotheses (inner width) c (z.augmented k g).journal :=
  let r : Row hypotheses (inner width) c (z.augmented k g).log :=
    ⟨_,pairRow ctx (RootCode.recordOk _ _) (z.siteOk k g) file.check sites.check⟩
  r.cast (RootCode.yes _ _ (z.bothOk k g)).symmEq

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
