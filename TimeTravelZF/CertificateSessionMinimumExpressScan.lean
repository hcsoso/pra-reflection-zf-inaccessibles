import TimeTravelZF.CertificateSessionMinimumExpressJournal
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

theorem stack (τ : Slots 2 m) (Γ : List (Formula m)) (hs : Frame S) (hf : Expressible f) :
    Expressible (fun xs => (S xs).language.stack τ (f xs) Γ) := by
  induction Γ with
  | nil => exact hf
  | cons A Γ ih => exact cons (hs.form τ A) ih

theorem stored (hs : Frame S) :
    Expressible (fun xs => (S xs).form (Layout.slotsFor k z.input)
      (Symbolic.saved k (Slot.unaryMark (.zero (S xs).arity)) (Slot.marker (S xs).arity))) := by
  obtain ⟨s,e⟩ := hs
  have he : ∀ xs, (S xs).arity = s.arity := by
    intro xs
    rw [← e xs]
    rfl
  let F (d : Nat) := Symbolic.saved k (Slot.unaryMark (.zero d)) (Slot.marker d)
  change Expressible (fun xs => (S xs).form (Layout.slotsFor k z.input) (F (S xs).arity))
  simp only [he]
  exact Frame.form ⟨s,e⟩ (Layout.slotsFor k z.input) (F s.arity)

theorem journal (hs : Frame S) (hg : Expressible g) :
    Expressible (fun xs => Assembly.conj
      (RootCode.record (FamilyCode.inner width) ((S xs).form (Layout.slotsFor k z.input)
        (Symbolic.saved k (Slot.unaryMark (.zero (S xs).arity)) (Slot.marker (S xs).arity))))
      (z.siteCode k (g xs))) :=
  augmented k z (stored k z hs) hg

theorem scanContext (P : Term 2 → Slot.Ports) (s f : Term 2 → Term 2)
    (τ : Slots 2 m) (Γ : List (Formula m))
    (hs : Frame (fun xs => frameAt (varying z f (fun _ => .zero) xs) k (P xs) (s xs)))
    (hf : Expressible f)
    (hg : Expressible (fun xs => (varying z f (fun _ => .zero) xs).screenCode k (P xs))) :
    Expressible (fun xs => stackAt (varying z f (fun _ => .zero) xs) k (P xs) τ Γ (s xs)) :=
  stack τ Γ hs (opened k z hf (journal k z hs hg) 1)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Expressible
