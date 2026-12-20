import TimeTravelZF.CertificateControllerFacts

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Template (Row HistoryRow Ambient)
open FamilyCode (inner ready grade moving physical pages checks)
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable (z : Fields) (k : Nat)

def read :=
  Template.components ((z.opened k).valid 0)
    (z.localOk k (ready k)) (z.localOk k (grade k)) (z.archiveOk k) (z.creditOk k)
    (z.localOk k (moving k)) (z.localOk k (physical k)) (RootCode.recordOk (FamilyCode.inner width) z.log)
    (z.localOk k (pages k)) (z.localOk k (checks k)) (z.facts k)

def readyProof : z.Fact k (z.localForm k (ready k)) := (z.read k).1
def gradeProof : z.Fact k (z.localForm k (grade k)) := (z.read k).2.1
def archiveProof : z.Fact k (z.archive k) := (z.read k).2.2.1
def creditProof : z.Fact k (z.credit k) := (z.read k).2.2.2.1
def movingProof : z.Fact k (z.localForm k (moving k)) := (z.read k).2.2.2.2.1
def physicalProof : z.Fact k (z.localForm k (physical k)) := (z.read k).2.2.2.2.2.1
def journalProof : z.Fact k z.journal := (z.read k).2.2.2.2.2.2.1
def pagesProof : z.Fact k (z.localForm k (pages k)) := (z.read k).2.2.2.2.2.2.2.1
def checksProof : z.Fact k (z.localForm k (checks k)) := (z.read k).2.2.2.2.2.2.2.2

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
