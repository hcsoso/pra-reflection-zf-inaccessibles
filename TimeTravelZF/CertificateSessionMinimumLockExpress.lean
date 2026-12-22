import TimeTravelZF.CertificateSessionMinimumLockUse
import TimeTravelZF.CertificateSessionMinimumPhysicalPackage
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Expressible
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Uniform (Fields hypotheses width)
open FamilyCode (inner)
variable {f g h : Term 2 → Term 2} (k : Nat) (z : Uniform.Fields)
set_option maxHeartbeats 450000


open Uniform.Fields.LaunchLog (frameAt stackAt)
open Pattern (Slots)

variable {m : Nat} {S : Term 2 → Slot 2}


open Uniform.Fields.LaunchLog (seedStack)

theorem starting (hf : Expressible f) (hg : Expressible g) :
    Expressible (fun xs => ((varying z f g xs).launching k).tail 2) := by
  have p : Expressible (fun xs => (varying z f g xs).property k) :=
    cons (const (.numeral 5)) (contents k z hf hg)
  have r : Expressible (fun xs => Assembly.neg ((varying z f g xs).initial k (z.predecessor k))) :=
    cons (const (.numeral 3)) (cons
      (cons (const (.numeral 5)) (cons (const (.numeral 2))
        (cons (const (z.predecessor k)) (cons (const (.numeral 2))
          (cons (const (Template.Root.rawLegal k width z.symbol 0
            (Inaccessible.Induction.language k).legal)) p))))) (const bottom))
  exact cons (raised 2 r) (const ((Uniform.ambient k).tail 2))

theorem firstContext (P : Term 2 → Slot.Ports) (s f : Term 2 → Term 2)
    (τ : Slots 2 m) (Γ : List (Formula m))
    (hs : Frame (fun xs => frameAt (varying z f (fun _ => .zero) xs) k (P xs) (s xs)))
    (hf : Expressible f)
    (hg : Expressible (fun xs => (varying z f (fun _ => .zero) xs).screenCode k (P xs))) :
    Expressible (fun xs => seedStack (varying z f (fun _ => .zero) xs) k (P xs) τ Γ (s xs)) :=
  stack τ Γ hs (starting k z hf (journal k z hs hg))

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Expressible
