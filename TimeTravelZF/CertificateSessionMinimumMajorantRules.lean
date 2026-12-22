import TimeTravelZF.CertificateSessionMinimumMajorantPaid

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260

open Pattern (eval)
open MinimumFold
open AmbientData (decoder)
open AmbientData.FramePack (good readSlot)
variable {d : Nat} {Γ : Aux.F → List (Formula m)} {X Y : Aux.F → Formula m}

open Scan Assembly

namespace Paid

def Costs (u : Aux.F → Term 2) :=
  ∃ f : Bound, ∀ A z, eval (two (formulaCode A) z) (u A) ≤ f.run (max (formulaCode A) z)

def code {X : Aux.F → Formula m}
    (p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (X A)) (A : Aux.F) :=
  ((p A).run (good m d parameter) ((decoder m).env parameter)
    ((decoder m).scope (Δ := []) parameter)).code

theorem pairCost {u v : Aux.F → Term 2} (p : Costs u) (q : Costs v) :
    Costs (fun A => cons (u A) (v A)) := by
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  refine ⟨square.after (f.sup g),fun A z => ?_⟩
  rw [Pattern.consEval]
  exact below (Nat.le_trans (hf A z) (Nat.le_max_left ..))
    (Nat.le_trans (hg A z) (Nat.le_max_right ..))

theorem step (d : Nat) (i : Nat) (hc : Below (fun A => context (Γ A)))
    (hx : Below (fun A => formula (X A))) {u : Aux.F → Term 2} (h : Costs u) :
    Costs (fun A =>
      let S := readSlot m d parameter
      let v := (decoder m).slots parameter
      let G := (decoder m).scope (Δ := []) parameter
      row (.unary (decoder m).width parameter) (S.language.stack v (G.tail 0) (Γ A))
        (S.form v (X A)) i (u A)) := by
  obtain ⟨p,hp⟩ := Below.annotate hc hx i (.constant 0)
  obtain ⟨q,hq⟩ := h
  let f := p.sup q
  obtain ⟨g,hg⟩ := canonical (Δ := []) m d parameter
  refine ⟨tree.after (g.after f),fun A z => ?_⟩
  let b := max (formulaCode A) z
  have r : ∀ i, two (formulaCode A) z i ≤ f.run b :=
    fun i => Fin.cases (Nat.le_trans (Nat.le_max_left ..) (f.grow _))
      (Fin.cases (Nat.le_trans (Nat.le_max_right ..) (f.grow _)) (fun j => Fin.elim0 j)) i
  have j : annotated (Γ A) (X A) i 0 ≤ f.run b :=
    Nat.le_trans (hp A) (Nat.le_trans (p.mono (Nat.le_max_left ..)) (Nat.le_max_left ..))
  have l := (hg _ _ r).basic.narrow j
  exact (l.enclose (u := u A) (.small (Nat.le_trans (hq A z)
    (Nat.le_trans (Nat.le_max_right ..) (g.grow _))))).le (Nat.le_trans j (g.grow _))

variable {S : Aux.F → Formula m}

theorem impIntro {p : ∀ A, Procedure (readSlot m d parameter) (X A :: Γ A) (Y A)}
    (h : Paid (Γ := fun A => X A :: Γ A) (X := Y) p) :
    Paid (Γ := Γ) (X := fun A => .imp (X A) (Y A)) (fun A => (p A).impIntro) := by
  have c : Below (fun A => node (formula (X A)) (context (Γ A))) := h.ctx
  have j := Below.arrow (X := X) c.first h.form
  exact ⟨c.second,j,step (Γ := Γ) d 1 c.second j (u := code (Γ := fun A => X A :: Γ A) (X := Y) p) h.cost⟩

theorem impElim {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.imp (X A) (Y A))}
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (X A)}
    (h : Paid (Γ := Γ) (X := fun A => .imp (X A) (Y A)) p)
    (r : Paid (Γ := Γ) (X := X) q) :
    Paid (Γ := Γ) (X := Y) (fun A => (p A).impElim (q A)) := by
  have j : Below (fun A => node 3 (node (formula (X A)) (formula (Y A)))) := h.form
  have u : Costs (code (Γ := Γ) (X := fun A => .imp (X A) (Y A)) p) := h.cost
  have v : Costs (code (Γ := Γ) (X := X) q) := r.cost
  exact ⟨h.ctx,j.second.second,step (X := Y) d 2 h.ctx j.second.second (pairCost u v)⟩

theorem conjLeft {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.conj (X A) (Y A))}
    (h : Paid (Γ := Γ) (X := fun A => .conj (X A) (Y A)) p) :
    Paid (Γ := Γ) (X := X) (fun A => (p A).conjLeft) := by
  have j : Below (fun A => node 2 (node (formula (X A)) (formula (Y A)))) := h.form
  have u : Costs (code (Γ := Γ) (X := fun A => .conj (X A) (Y A)) p) := h.cost
  exact ⟨h.ctx,j.second.first,step (X := X) d 3 h.ctx j.second.first u⟩

theorem conjRight {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.conj (X A) (Y A))}
    (h : Paid (Γ := Γ) (X := fun A => .conj (X A) (Y A)) p) :
    Paid (Γ := Γ) (X := Y) (fun A => (p A).conjRight) := by
  have j : Below (fun A => node 2 (node (formula (X A)) (formula (Y A)))) := h.form
  have u : Costs (code (Γ := Γ) (X := fun A => .conj (X A) (Y A)) p) := h.cost
  exact ⟨h.ctx,j.second.second,step (X := Y) d 4 h.ctx j.second.second u⟩

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
