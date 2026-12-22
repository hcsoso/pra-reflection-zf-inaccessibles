import TimeTravelZF.CertificateSessionMinimumContextVary
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.ContextCode
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (fst snd pair)
open PathFold.Packed
open Uniform (hypotheses admissible)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Pattern (Slots)
variable {m : Nat} {w g t a : Term 2} {σ : Slots 2 m} {S : Slot 2}
set_option maxHeartbeats 450000
set_option maxRecDepth 4000

namespace Vary
open HistoryInduction
variable {L : Language} {Γ : List (Formula m)} {A : Formula m}

def run (U : Slot 3) (v : Admissible hypotheses σ w) (g : Term 3)
    (rule : Procedure (guarded U) Γ A) (L : Language) :
    let τ := direct (fun j => (σ 0 j).subst shrink)
    HistoryRow L (premises (g.subst inputs) w) (w.subst shrink)
      ((guarded U).language.stack τ (g.subst inputs) Γ) ((guarded U).form τ A) := by
  have ctx : Proof (premises (g.subst inputs) w) (envOk (w.subst shrink) (g.subst inputs)) :=
    .logical (.premise .zero)
  exact (rule.run (good U) (valid _ v) (ClaimCode.Path.fromEnv ctx)).history L

def check (U : Slot 3) (v : Admissible hypotheses σ w) (g : Term 3)
    (rule : Procedure (guarded U) Γ A) (L : Language) (xs : Term 2)
    (ok : (Rename.slot (bind xs) U).Good hypotheses)
    (ctx : Proof hypotheses (envOk w (g.subst (bind xs)))) :
    let S := Rename.slot (bind xs) U
    Proof hypotheses ((rules L).ok ((run U v g rule L).code.subst (expand xs)) w
      (S.language.stack σ (g.subst (bind xs)) Γ) (S.form σ A)) := by
  let τ := direct (fun j => (σ 0 j).subst shrink)
  let r := run U v g rule L
  have p := instantiate (c := (guarded U).language.stack τ (g.subst inputs) Γ)
    (a := (guarded U).form τ A) (t := Scan.read (rules L).scanner r.code)
    ctx (resolve g xs) r.check
  rw [Scan.read,Term.subst_unary,stackSub,Rename.subForm] at p
  let h := matchSlot U xs ok
  exact p.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
    (h.context _ _ (align v xs) (resolve g xs) Γ) (h.formulas _ _ (align v xs) A)))

theorem family {F : Term 2 → Slot 2} {G : Term 2 → Term 2}
    (hs : Frame F) (hg : Expressible G)
    (ok : ∀ xs, (F xs).Good hypotheses)
    (v : Admissible hypotheses σ w)
    (ctx : ∀ xs, Proof hypotheses (envOk w (G xs)))
    (rule : ∀ T : Slot 2, T.arity = (F .zero).arity → Procedure T Γ A) :
    Nonempty (Batch L w (fun xs => (F xs).language.stack σ (G xs) Γ)
      (fun xs => (F xs).form σ A)) := by
  obtain ⟨U,hU⟩ := hs
  obtain ⟨u,hu⟩ := hg
  let p := rule (guarded U) (by rw [← hU]; rfl)
  refine ⟨⟨_,substituted Expressible.variableArg (run U v u p L).code,fun xs => ?_⟩⟩
  rw [← hU xs,← hu xs]
  exact check U v u p L xs (by rw [hU]; exact ok xs) (by rw [hu]; exact ctx xs)

end Vary

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.ContextCode
