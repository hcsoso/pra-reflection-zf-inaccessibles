import TimeTravelZF.CertificateSessionMinimumMajorantLegacy

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260

namespace GateTest
theorem exchangeBoth {x y : Aux.F → Term n} {X : Aux.F → Formula n}
    (h : Equal x y) (p : Der (fun A => Gates.relates (X A) (x A)))
    (i : Below (fun A => formula (X A))) (j : Below (fun A => formula (X A).weaken)) :
    Der (fun A => Gates.relates (X A) (y A)) := by
  let B (A : Aux.F) := Gates.relates (X A).weaken (.var 0)
  have inst (A : Aux.F) (t : Term n) :
      (B A).instantiate t = Gates.relates (X A) t := by
    simp only [B,Gates.relates,Formula.instantiate,Formula.subst,Term.subst_one,Term.subst,
      Fin.cases_zero,Formula.weaken,Formula.subst_rename]
    rw [show (Fin.cases t Term.var : Fin (n+1) → Term n) ∘ Fin.succ = Term.var by rfl,
      Formula.subst_var]
  obtain ⟨u,hu⟩ := h.cert
  obtain ⟨q,hq⟩ := p
  let r (A : Aux.F) := Proof.replace (B A) (u A)
    ((congrArg (Proof []) (inst A (x A))).mpr (q A))
  refine ⟨fun A => (congrArg (Proof []) (inst A (y A))).mp (r A),?_⟩
  have hb : Below (fun A => formula (B A)) :=
    (j.arrow (Y := fun _ => .eq (.var 0) .one) (.constant _)).both
      ((Below.arrow (X := fun _ => .eq (.var 0) .one) (.constant _) j))
  have hx : Below (fun A => formula (Gates.relates (X A) (y A))) :=
    (i.arrow (h.dst.pair (b := fun _ => .one) (.constant _))).both
      ((h.dst.pair (b := fun _ => .one) (.constant _)).arrow i)
  apply (Below.annotate (Γ := fun _ => []) (.constant _) hx 14
    (hb.join (hu.join hq))).congr
  intro A
  apply Nat.le_of_eq
  unfold r
  erw [Raw.cast (inst A (y A)).symm _ (congrArg (Proof []) (inst A (y A))).symm,arithmetic,
    Raw.mpr (inst A (x A)),inst]

def relation (x : Fin 8 → Term n) :=
  Gates.relates (body x) (accepted x)

theorem equiv : Nonempty (Proof [] (relation Term.var)) := by
  let X := body (n := 8) Term.var
  have free : QuantifierFree X := by
    repeat' first | apply QuantifierFree.conj | exact .eq _ _
  have proj (i : Fin 8) : Reads (n := 8) Term.var (fun _ => .proj i) (fun _ => .var i) :=
    .fixed (.equation (.proj i _))
  have r : Reads Term.var (fun _ => Test.code X) (fun _ => accepted (n := 8) Term.var) :=
    meetAt (eqAt (proj 0) (proj 1)) (meetAt (eqAt (proj 2) (proj 3))
      (meetAt (eqAt (proj 4) (proj 5)) (eqAt (proj 6) (proj 7))))
  obtain ⟨p,_⟩ := r.out.cert
  let P := Formula.eq (accepted (n := 8) Term.var) .one
  have j : Proof [P] P := .logical (.premise .zero)
  have h := (Test.correct Term.var free).take ((PRA.under P (p (.eq 0 0))).eqTrans j)
  rw [Formula.subst_var] at h
  have k : Proof [X] X := .logical (.premise .zero)
  have l := (Test.correct Term.var free).give (Γ := [X])
    ((congrArg (Proof [X]) (Formula.subst_var X)).mpr k)
  exact ⟨.conjIntro (.impIntro ((PRA.under X (p (.eq 0 0))).symmEq.eqTrans l)) (.impIntro h)⟩

theorem compare {t : Aux.F → Term n} {v : Aux.F → Fin 8 → Term n}
    (h : Equal t (fun A => accepted (v A))) (hv : ∀ i, Small (fun A => v A i)) :
    Der (fun A => Gates.relates (body (v A)) (t A)) := by
  obtain ⟨p⟩ := equiv
  have q := Der.fixed p hv
  have e (A : Aux.F) : (relation Term.var).subst (v A) = relation (v A) := by
    simp only [relation,Gates.relates,body,accepted,meet,eq,iteLt,Formula.subst,Term.subst_ternary,
      Term.subst_binary,Term.subst_one,Term.numeral,Term.subst_unary,Term.subst_zero,Term.subst]
  simp only [e] at q
  exact exchangeBoth h.symm q (Der.formSub (body Term.var) hv)
    (Der.formSub (body Term.var) (σ := fun A i => rise (v A i)) (fun i => (hv i).liftTerm))

variable {f0 f1 f2 f3 f4 f5 f6 f7 : Aux.F → Program m}
variable {x0 x1 x2 x3 x4 x5 x6 x7 : Aux.F → Term n}
theorem fourBoth (σ : Fin m → Term n) {t : Aux.F → Term n}
    (h : Equal t (fun A => .app (andP (equalP (f0 A) (f1 A))
      (andP (equalP (f2 A) (f3 A)) (andP (equalP (f4 A) (f5 A))
      (equalP (f6 A) (f7 A))))) σ))
    (h0 : Reads σ f0 x0)
    (h1 : Reads σ f1 x1)
    (h2 : Reads σ f2 x2)
    (h3 : Reads σ f3 x3)
    (h4 : Reads σ f4 x4)
    (h5 : Reads σ f5 x5)
    (h6 : Reads σ f6 x6)
    (h7 : Reads σ f7 x7) :
    Der (fun A => Gates.relates
      (body (eight (x0 A) (x1 A) (x2 A) (x3 A) (x4 A) (x5 A) (x6 A) (x7 A))) (t A)) := by
  have q := meetAt (eqAt h0 h1) (meetAt (eqAt h2 h3) (meetAt (eqAt h4 h5) (eqAt h6 h7)))
  exact compare (v := fun A => eight (x0 A) (x1 A) (x2 A) (x3 A) (x4 A) (x5 A) (x6 A) (x7 A))
    (h.trans q.out) (Fin.cases h0.out.dst (Fin.cases h1.out.dst (Fin.cases h2.out.dst
      (Fin.cases h3.out.dst (Fin.cases h4.out.dst (Fin.cases h5.out.dst
      (Fin.cases h6.out.dst (Fin.cases h7.out.dst (fun i => Fin.elim0 i)))))))))

theorem selfRead {t : Aux.F → Term n} (h : Small t) :
    Reads Term.var (fun A => Test.term (t A)) t :=
  ⟨h.compiled,(Equal.test Term.var h).changeRight (fun A => Term.subst_var (t A))⟩

theorem fourLaw (h0 : Small x0)
    (h1 : Small x1)
    (h2 : Small x2)
    (h3 : Small x3)
    (h4 : Small x4)
    (h5 : Small x5)
    (h6 : Small x6)
    (h7 : Small x7) :
    let X := fun A => body (eight (x0 A) (x1 A) (x2 A) (x3 A) (x4 A) (x5 A) (x6 A) (x7 A))
    Der (fun A => Gates.relates (X A) (.app (Test.code (X A)) Term.var)) := by
  have q := meetAt (eqAt (selfRead h0) (selfRead h1)) (meetAt (eqAt (selfRead h2) (selfRead h3))
    (meetAt (eqAt (selfRead h4) (selfRead h5)) (eqAt (selfRead h6) (selfRead h7))))
  exact fourBoth Term.var (.refl q.out.src) (selfRead h0)
    (selfRead h1)
    (selfRead h2)
    (selfRead h3)
    (selfRead h4)
    (selfRead h5)
    (selfRead h6)
    (selfRead h7)

end GateTest
end TimeTravelZF.Arithmetic.Certificate.Majorant
