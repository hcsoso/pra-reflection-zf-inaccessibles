import TimeTravelZF.CertificateGuardPorts

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
variable (z : Fields) (k : Nat) (P : Ports)

def sourceFormula :=
  let Q := z.bind k P
  Symbolic.saved k (Q.priceChannel k (frameWidth k)) (Q.scanner k (frameWidth k))

def withJournal : Fields :=
  { z with log := (z.frame k P).form (Layout.slotsFor k z.input) (z.sourceFormula k P) }

def journalValid (ok : (z.frame k P).Good hypotheses) :
    Proof hypotheses (well (FamilyCode.inner width) (z.withJournal k P).log) :=
  (z.frame k P).formulaOk ok (Template.Root.fields k width z.symbol) _

def frameJournal (ok : (z.frame k P).Good hypotheses) :
    (z.withJournal k P).frameFact k P (z.sourceFormula k P) :=
  ((z.withJournal k P).originalProof k (z.withJournal k P).admission).cast
    (RootCode.yes _ _ (z.journalValid k P ok))

def guardedFrame : (z.frame k P.guarded).Good hypotheses :=
  (z.bind k P).guardedOk k (frameWidth k)

def savedJournal : (z.withJournal k P.guarded).frameFact k P.guarded (z.sourceFormula k P.guarded) :=
  z.frameJournal k P.guarded (z.guardedFrame k P)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
