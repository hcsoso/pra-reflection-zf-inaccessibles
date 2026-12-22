import TimeTravelZF.CertificateSessionMinimumMajorantApplications
import TimeTravelZF.CertificateSessionMinimumMajorantFields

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


variable {x y : Aux.F → Term m}


variable {z a b c : Aux.F → Term m} {σ : Aux.F → Fin k → Term m}

theorem applyTwo {f : Aux.F → Program 2} {P Q : Program k}
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (.app P (σ A)) (x A))}
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (.app Q (σ A)) (y A))}
    (gt : 3 < d) (hf : Priced f) (hs : ∀ i, Small (fun A => σ A i)) (hp : Paid p) (hq : Paid q) :
    Paid (Γ := Γ) (X := fun A => .eq (.app ((f A).apply₂ P Q) (σ A)) (.binary (f A) (x A) (y A)))
      (fun A => Procedure.applyTwo gt (f A) (p A) (q A)) := by
  let C := fun A => Formula.eq (.app P (σ A)) (x A)
  let U := fun A => Formula.eq (.app Q (σ A)) (y A)
  let Δ := fun A => U A :: C A :: Γ A
  have c := hp.form.cons hp.ctx
  have u := hq.form.cons c
  have lhs : Small (fun A => .app ((f A).apply₂ P Q) (σ A)) :=
    Below.app (f := fun A => (f A).apply₂ P Q) (xs := σ)
      ((Below.constant 3).join ((Below.constant 2).join (hf.join (.constant _)))) hs
  let v : Aux.F → Fin 2 → Term m := fun A => Fin.cases (x A) (Fin.cases (y A) Fin.elim0)
  have rhs := Below.app (f := f) (xs := v) hf
    (Fin.cases hp.ends.2 (Fin.cases hq.ends.2 (fun i => Fin.elim0 i)))
  have h := lhs.pair rhs
  unfold Procedure.applyTwo
  refine impElim (impElim ?_ hp) hq
  apply small gt
  exact Below.annotate hp.ctx (hp.form.arrow (hq.form.arrow h)) 1
    (Below.annotate c (hq.form.arrow h) 1
      (RowBound.binary (Γ := Δ) (σ := σ) (P := P) (Q := Q) (x := x) (y := y)
        (p := fun _ => .logical (.premise (.succ .zero))) (q := fun _ => .logical (.premise .zero))
        hf hs (Below.annotate u hp.form 0 (.constant 1)) (Below.annotate u hq.form 0 (.constant 0))))


theorem applyThree {f : Aux.F → Program 3} {P Q R : Program k}
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (.app P (σ A)) (x A))}
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (.app Q (σ A)) (y A))}
    {r : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (.app R (σ A)) (z A))}
    (gt : 3 < d) (hf : Priced f) (hs : ∀ i, Small (fun A => σ A i))
    (hp : Paid p) (hq : Paid q) (hr : Paid r) :
    Paid (Γ := Γ) (X := fun A => .eq (.app ((f A).apply₃ P Q R) (σ A))
      (.ternary (f A) (x A) (y A) (z A)))
      (fun A => Procedure.applyThree gt (f A) (p A) (q A) (r A)) := by
  let C := fun A => Formula.eq (.app P (σ A)) (x A)
  let U := fun A => Formula.eq (.app Q (σ A)) (y A)
  let V := fun A => Formula.eq (.app R (σ A)) (z A)
  let Δ := fun A => V A :: U A :: C A :: Γ A
  have c := hp.form.cons hp.ctx
  have u := hq.form.cons c
  have all := hr.form.cons u
  have lhs : Small (fun A => .app ((f A).apply₃ P Q R) (σ A)) :=
    Below.app (f := fun A => (f A).apply₃ P Q R) (xs := σ)
      ((Below.constant 3).join ((Below.constant 3).join (hf.join (.constant _)))) hs
  let v : Aux.F → Fin 3 → Term m := fun A =>
    Fin.cases (x A) (Fin.cases (y A) (Fin.cases (z A) Fin.elim0))
  have rhs := Below.app (f := f) (xs := v) hf
    (Fin.cases hp.ends.2 (Fin.cases hq.ends.2 (Fin.cases hr.ends.2 (fun i => Fin.elim0 i))))
  have h := lhs.pair rhs
  unfold Procedure.applyThree
  refine impElim (impElim (impElim ?_ hp) hq) hr
  apply small gt
  exact Below.annotate hp.ctx (hp.form.arrow (hq.form.arrow (hr.form.arrow h))) 1
    (Below.annotate c (hq.form.arrow (hr.form.arrow h)) 1 (Below.annotate u (hr.form.arrow h) 1
      (RowBound.ternary (Γ := Δ) (σ := σ) (P := P) (Q := Q) (R := R) (x := x) (y := y) (z := z)
        (p := fun _ => .logical (.premise (.succ (.succ .zero))))
        (q := fun _ => .logical (.premise (.succ .zero))) (r := fun _ => .logical (.premise .zero))
        hf hs (Below.annotate all hp.form 0 (.constant 2)) (Below.annotate all hq.form 0 (.constant 1))
          (Below.annotate all hr.form 0 (.constant 0)))))

theorem mapThree (gt : 3 < d) (f : Program 3)
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (a A))}
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (y A) (b A))}
    {r : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (z A) (c A))}
    (hp : Paid p) (hq : Paid q) (hr : Paid r) :
    Paid (Γ := Γ) (X := fun A => .eq (.ternary f (x A) (y A) (z A)) (.ternary f (a A) (b A) (c A)))
      (fun A => Procedure.mapThree gt f (p A) (q A) (r A)) := by
  let ts : Aux.F → Fin 3 → Term m := fun A =>
    Fin.cases (x A) (Fin.cases (y A) (Fin.cases (z A) Fin.elim0))
  have hs : ∀ i, Small (fun A => ts A i) :=
    Fin.cases hp.ends.1 (Fin.cases hq.ends.1 (Fin.cases hr.ends.1 (fun i => Fin.elim0 i)))
  have pt (j : Fin 3) := RowBound.projecting (σ := ts) j hp.ctx hs
  have left := RowBound.ternary (σ := ts) (f := fun _ => f) (.constant _) hs (pt 0) (pt 1) (pt 2)
  exact chainEq gt (small gt (RowBound.flip left))
    (applyThree (σ := ts) (f := fun _ => f) gt (.constant _) hs
      (chainEq gt (small gt (pt 0)) hp) (chainEq gt (small gt (pt 1)) hq)
      (chainEq gt (small gt (pt 2)) hr))

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
