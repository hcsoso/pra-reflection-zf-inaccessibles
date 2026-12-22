import TimeTravelZF.CertificateSessionHistoryStartPorts
import TimeTravelZF.CertificateControllerBody

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (pairMove)
open Inaccessible.Induction
variable {Δ : List (Formula 2)} {x y : Term 2}
set_option maxHeartbeats 900000

namespace LaunchLog

def raised (e : Proof Δ (.eq x y)) (d : Nat) :
    Proof Δ (.eq (Nat.repeat raisedGoal d x) (Nat.repeat raisedGoal d y)) := by
  induction d with
  | zero => exact e
  | succ d ih => exact mapTwo Shift.form ih (.refl _)

variable (z : Fields) (k : Nat)

def revise (x : Term 2) : Fields := { z with log := x }

def contents (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq ((revise z x).contents k) ((revise z y).contents k)) := by
  have r := Slot.PortAgreement.record (FamilyCode.inner width) e
  exact pairMove 2 (.refl _) (pairMove 2
    (pairMove 2 (.refl _) (pairMove 2 r (.refl _))) (.refl _))

def property (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq ((revise z x).property k) ((revise z y).property k)) :=
  mapTwo .nodeCode (.refl _) (contents z k e)

def denied (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq ((revise z x).denied k) ((revise z y).denied k)) :=
  pairMove 3 (mapTwo .nodeCode (.refl _) (pairMove 2 (.refl _)
    (pairMove 2 (.refl _) (mapTwo Shift.form (property z k e) (.refl _))))) (.refl _)

def latest (e : Proof Δ (.eq x y)) (d : Nat) :
    Proof Δ (.eq (((revise z x).lastAmbient k).tail (d+1)) (((revise z y).lastAmbient k).tail (d+1))) := by
  let L := Inaccessible.Induction.language k
  let b := Layout.amount k (z.input 0)
  have p := property z k e
  have r : Proof Δ (.eq (Maximal.finalRow L b ((revise z x).property k))
      (Maximal.finalRow L b ((revise z y).property k))) :=
    pairMove 2 (mapTwo (TI.memberP L) (.refl _) p)
      (pairMove 3 (mapTwo (TI.moreP L) (.refl _) p) (.refl _))
  exact mapTwo .nodeCode (raised r (d+1))
    (mapTwo .nodeCode (raised (mapTwo .nodeCode (.refl (.numeral 5)) r) (d+2)) (.refl _))

/-- At any positive depth both journal hypotheses and both occurrences
    of the induction property are compared after the required shifts. -/
def opened (e : Proof Δ (.eq x y)) (d : Nat) :
    Proof Δ (.eq (((revise z x).opened k).tail (d+1)) (((revise z y).opened k).tail (d+1))) := by
  have c := contents z k e
  exact mapTwo .nodeCode (raised c (d+1))
    (mapTwo .nodeCode (raised (mapTwo .nodeCode (.refl (.numeral 5)) c) (d+2))
      (mapTwo .nodeCode (raised (denied z k e) (d+2)) (latest z k e (d+1))))

end LaunchLog
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
