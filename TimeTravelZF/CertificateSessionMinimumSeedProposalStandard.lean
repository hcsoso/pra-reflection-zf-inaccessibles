import TimeTravelZF.CertificateSessionMinimumSeedProposalShared
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic Dynamic.Session
variable {n m : Nat} {S T : Slot 2}
variable {A B : Slot 2 → Formula n}
set_option maxHeartbeats 560000
set_option maxRecDepth 6500
set_option pp.maxSteps 160

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve
variable (k : Nat)

def normal {f : Slot 2 → Program 1} (ok : Head f) :
    Head (fun S => Mode.Screen.ordinary k (f S)) := by derive_shared

def parts := Parts.mk baseHead
  (screened k (singleHead 2 (by decide)) (singleHead 0 (by decide)))
  (normal k (singleHead 2 (by decide)))
  (constant Frozen.requestInit)
  (sendTable k (spareHead 1 (by decide)) (outbound (physicalHead 6 (by decide) (by decide))))
  (replyTable k (spareHead 1 (by decide)) (inbound k (physicalHead 7 (by decide) (by decide))))
  scanner

def realize {r s t q : Slot 2 → Program 1} {u v c : Slot 2 → Program 3}
    (_ : Parts r s t q u v c) (S : Slot 2) := device k r s t q u v c S

def standard (d : Nat) (gt : 7 < d) : Session :=
  let sel : Program 3 := Program.comp (.proj (⟨1,by omega⟩ : Fin d)) (Slot.blanks d)
  let raw := Slot.unaryMark (.proj (⟨2,by omega⟩ : Fin d))
  let gate := Slot.unaryMark (.proj (⟨0,by omega⟩ : Fin d))
  ⟨k,Slot.unaryMark (.zero d),Mode.Screen.site k raw gate,Mode.Screen.ordinary k raw,
    Frozen.requestInit,controllerSend k sel (outgoing d gt),controllerReply k sel (incoming k d gt),
    Slot.marker d,.zero 2⟩

theorem realizeEq (S : Slot 2) (gt : 7 < S.arity) :
    realize k (parts k) S = standard k S.arity gt := by
  have b : 1 < S.arity := by omega
  have u : 2 < S.arity := by omega
  have v : 0 < S.arity := by omega
  have six : 6 < S.arity := by omega
  simp only [realize,parts,device,spare,single,dite_eq_left gt,dite_eq_left six,
    dite_eq_left b,dite_eq_left u,dite_eq_left v]
  rfl

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
