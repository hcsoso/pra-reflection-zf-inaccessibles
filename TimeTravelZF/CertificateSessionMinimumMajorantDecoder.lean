import TimeTravelZF.CertificateSessionMinimumMajorantStack
import TimeTravelZF.CertificateSessionMinimumFramePack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Scan Assembly Template Parameter
open Pattern (eval consEval numeralEval Slots)
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Inputs
open MinimumFold
open MinimumFold.AmbientData (decoder)
open MinimumFold.AmbientData.FramePack (readSlot field ternary unary)
variable {m n b r d : Nat} {ρ : Fin 2 → Nat} {Δ : List (Formula 2)}

theorem indexed (p : Fin m → Program n) : ∃ f : Bound, ∀ i, controls (p i) f := by
  induction m with
  | zero => exact ⟨.same,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨f,hf⟩ := majorize (p 0)
    obtain ⟨g,hg⟩ := ih (fun i => p i.succ)
    refine ⟨f.sup g,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact fun u x h => Nat.le_trans (hf u x h) (Nat.le_max_left ..)
    | succ j => exact fun u x h => Nat.le_trans (hg j u x h) (Nat.le_max_right ..)

theorem terms (v : Fin m → Term 2) :
    ∃ f : Bound, ∀ (b : Nat) (ρ : Fin 2 → Nat), (∀ j, ρ j ≤ b) →
      ∀ i, eval ρ (v i) ≤ f.run b := by
  obtain ⟨f,h⟩ := indexed (fun i => Test.term (v i))
  exact ⟨f,fun b ρ e i => h i b ρ e⟩

theorem symbols (m d : Nat) (p : Term 2) :
    ∃ f : Bound, ∀ (b : Nat) (ρ : Fin 2 → Nat), (∀ j, ρ j ≤ b) →
      Symbols (readSlot m d p) ρ (f.run b) := by
  obtain ⟨f,hf⟩ := terms (fun j : Fin 13 => RootCode.guardThree (field m j p))
  obtain ⟨g,hg⟩ := terms (fun j : Fin 13 => RootCode.gate (field m j p))
  obtain ⟨u,hu⟩ := majorize (Test.term (RootCode.gate (Term.zero : Term 2)))
  refine ⟨f.sup (g.sup u),fun b ρ e => ⟨fun i => ?_,fun i => ?_⟩⟩
  · exact Nat.le_trans (hf _ _ e (ternary i)) (Nat.le_max_left ..)
  · change eval _ (RootCode.gate (unary m p i)) ≤ _
    unfold unary
    split
    · exact Nat.le_trans (hg _ _ e _) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
    · exact Nat.le_trans (hu _ _ e) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

theorem width (j : Nat) : Pattern.width (.zero : Term 2) j = .numeral j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (Term.unary .succ) ih

theorem liftBound {f : Bound} (hf : controls Substitution.raise f)
    (xs : Fin m → Term 2) (i : Fin m) (j : Nat) (le : j ≤ b) (hi : eval ρ (xs i) ≤ b) :
    eval ρ (ClaimCode.Path.ArithmeticRead.direct xs j i) ≤ f.run b := by
  have e := Pattern.Standard.closed (ClaimCode.Path.ArithmeticRead.directEq xs j i) ρ
  rw [e]
  change eval ρ (.binary Substitution.raise (Pattern.width .zero j) (xs i)) ≤ _
  rw [TupleCode.binaryEval,width,numeralEval]
  apply hf
  intro a
  exact Fin.cases le (Fin.cases hi (fun v => Fin.elim0 v)) a

theorem slots (m : Nat) (p : Term 2) :
    ∃ f : Bound, ∀ (b : Nat) (ρ : Fin 2 → Nat), (∀ j, ρ j ≤ b) →
      Cells ρ ((decoder m).slots p) (f.run b) b := by
  obtain ⟨f,hf⟩ := terms (fun i => Term.unary ((decoder m).cell i) p)
  obtain ⟨g,hg⟩ := majorize Substitution.raise
  refine ⟨(g.after f).sup square,fun b ρ e => ⟨fun j le i => ?_,fun j le => ?_⟩⟩
  · exact Nat.le_trans (liftBound hg (fun i => Term.unary ((decoder m).cell i) p) i j
      (Nat.le_trans le (f.grow _)) (hf _ _ e i)) (Nat.le_max_left ..)
  · exact Nat.le_trans (below (Nat.zero_le _) le) (Nat.le_max_right ..)

theorem repeated {f : Bound} (hf : controls Shift.liftContext f) {t : Term 2}
    (h : eval ρ t ≤ b) (d : Nat) : eval ρ (Nat.repeat outerCtx d t) ≤ f.iter d b := by
  induction d with
  | zero => exact h
  | succ d ih =>
    change Shift.liftContext.eval (Fin.cases (eval ρ (Nat.repeat outerCtx d t)) Fin.elim0) ≤
      f.run (f.iter d b)
    apply hf
    intro i
    exact Fin.cases ih (fun j => Fin.elim0 j) i

theorem canonical (m d : Nat) (p : Term 2) :
    ∃ f : Bound, ∀ (b : Nat) (ρ : Fin 2 → Nat), (∀ j, ρ j ≤ b) →
      Resources ρ (readSlot m d p) ((decoder m).slots p)
        ((decoder m).scope (Δ := Δ) p) (f.run b) b := by
  obtain ⟨f,hf⟩ := symbols m d p
  obtain ⟨g,hg⟩ := slots m p
  obtain ⟨u,hu⟩ := majorize (Test.term (.unary (decoder m).width p))
  obtain ⟨v,hv⟩ := majorize (Test.term (.unary (decoder m).context p))
  obtain ⟨j,hj⟩ := majorize Shift.liftContext
  refine ⟨(f.sup g).sup ((square.after u).sup (j.repeatAt v .same)),fun b ρ e => ?_⟩
  obtain ⟨h₁,h₂⟩ := hf _ _ e
  obtain ⟨h₃,h₄⟩ := hg _ _ e
  constructor
  · exact ⟨fun i => Nat.le_trans (h₁ i) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)),
      fun i => Nat.le_trans (h₂ i) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))⟩
  · exact ⟨fun d h i => Nat.le_trans (h₃ d h i)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)),
      fun d h => Nat.le_trans (h₄ d h) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))⟩
  · refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
    have h : eval ρ (.unary (decoder m).width p) ≤ u.run b := hu b ρ e
    have := u.grow b
    change _ ≤ node (u.run b) (u.run b)
    simp only [node,pair,Nat.lt_irrefl,ite_false]
    omega
  · intro a ha
    have h : eval ρ (.unary (decoder m).context p) ≤ v.run b := hv b ρ e
    exact Nat.le_trans (Nat.le_trans (repeated hj h a) (j.iterLe ha _))
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

end TimeTravelZF.Arithmetic.Certificate.Majorant
