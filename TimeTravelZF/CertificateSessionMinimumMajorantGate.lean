import TimeTravelZF.CertificateSessionMinimumMajorantTest
import TimeTravelZF.CertificateGateSchema
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260


namespace GateTest
def eight (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : Term n) : Fin 8 → Term n :=
  Fin.cases x₀ (Fin.cases x₁ (Fin.cases x₂ (Fin.cases x₃
    (Fin.cases x₄ (Fin.cases x₅ (Fin.cases x₆ (Fin.cases x₇ Fin.elim0)))))))

variable {f0 f1 f2 f3 f4 f5 f6 f7 : Aux.F → Program m}
variable {x0 x1 x2 x3 x4 x5 x6 x7 : Aux.F → Term n}
theorem four (σ : Fin m → Term n) {t : Aux.F → Term n}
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
    Der (fun A => .imp (.eq (t A) .one)
      (body (eight (x0 A) (x1 A) (x2 A) (x3 A) (x4 A) (x5 A) (x6 A) (x7 A)))) := by
  have q := meetAt (eqAt h0 h1) (meetAt (eqAt h2 h3) (meetAt (eqAt h4 h5) (eqAt h6 h7)))
  exact exchange (v := fun A => eight (x0 A) (x1 A) (x2 A) (x3 A) (x4 A) (x5 A) (x6 A) (x7 A))
    (h.trans q.out) (Fin.cases h0.out.dst (Fin.cases h1.out.dst (Fin.cases h2.out.dst
      (Fin.cases h3.out.dst (Fin.cases h4.out.dst (Fin.cases h5.out.dst
      (Fin.cases h6.out.dst (Fin.cases h7.out.dst (fun i => Fin.elim0 i)))))))))

theorem call (σ : Fin m → Term n) (fs : Arguments m k)
    (τ : Fin k → Term n) {v : Aux.F → Program k} (hv : Priced v)
    (q : ∀ i, Proof [] (.eq (argumentTerms σ fs i) (τ i))) :
    Equal (fun A => .app (.comp (v A) fs) σ) (fun A => .app (v A) τ) := by
  have h := Equal.comp (fs := fun _ => fs) σ hv (.constant _)
  exact Equal.replace (v := fun _ => τ) hv h (fun i => .fixed (q i))

open TreeScan TreeScan.Travel
open TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Minimum.Gate
open Archive Archive.Links Archive.Links.Cert.Vault.Special
open Annotation (consEq)

theorem price : Priced (fun A => Test.code (schema A)) := by
  obtain ⟨t,ht⟩ := GateCode.schema
  obtain ⟨f,hf⟩ := majorize (Test.term t)
  refine ⟨f,fun A => ?_⟩
  change program (Test.code (schema A)) ≤ _
  rw [← ht]
  exact hf _ _ (fun i => Fin.cases (Nat.le_refl _) (fun j => Fin.elim0 j) i)

theorem openGate (k f j v pc l w u ctx xs ann refs : Term n) :
    let row := Mixed.item k f j v pc l w u ctx xs ann refs
    Equal (fun A => .unary (Minimum.Gate.code A) row)
      (fun A => .app (Test.code (schema A)) (values f w ctx)) := by
  let row := Mixed.item k f j v pc l w u ctx xs ann refs
  let ys : Fin 1 → Term n := Fin.cases row Fin.elim0
  have data : Proof [] (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _)
  have id := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys id).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  refine call ys fields (values f w ctx) price ?_
  exact consEq ((unaryComp .leftCode _ ys rest).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys p3).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _)) (fun i => Fin.elim0 i)))



open MinimumRebuildCode (Produces)
open Grid

theorem receiver : Small (fun A => Minimum.receiver (n := n) A) := by
  apply Below.generated (x := fun A => Minimum.receiver A)
  unfold Minimum.receiver Exit.neg push
  apply Produces.bin _ (.fixed _)
  exact Produces.quote (.quoted GateCode.receiverBody)

theorem parameters : Small (fun A => Minimum.parameters (n := n) A) := by
  apply Below.generated (x := fun A => Minimum.parameters A)
  unfold Minimum.parameters Travel.pair Minimum.rest
  apply Produces.bin _ (.fixed _)
  apply Produces.quote
  apply GateCode.Generates.quoted (x := BinderCode.raiseN (.var 0))
  intro A
  exact BinderCode.raiseNEq (x := .var 0) (C := A) rfl

def field (x : Aux.F → Term 1) (A : Aux.F) := Term.unary (n := n) (Test.term (x A)) .zero

theorem questionAt (σ : Fin 3 → Term n) :
    Reads σ (fun A => Test.term (Minimum.question A)) (field Minimum.question) := by
  have h := Equal.test σ (t := fun A => Minimum.question A) (.generated Produces.question)
  have q := Equal.test (n := n) (Fin.cases .zero Fin.elim0 : Fin 1 → Term n)
    (t := fun A => Minimum.question A) (.generated Produces.question)
  refine ⟨Below.compiled (a := fun A => Minimum.question A) (.generated Produces.question),
    h.trans (q.changeRight ?_).symm⟩
  intro A
  simp only [Minimum.question,tagTerm,TreeScan.Library.Encode.val,Term.numeral,
    Term.subst_binary,Term.subst_zero,Term.subst_unary]

def box (j : Term n) (A : Aux.F) := push (field Minimum.receiver A)
  (Travel.mapped Minimum.entryCode (indices j) (field Minimum.parameters A))

theorem contextAt (σ : Fin 3 → Term n) (j : Term 3) :
    Reads σ (fun A => Test.term (Minimum.contextAt A j)) (box (j.subst σ)) := by
  have h : Small (fun A => Minimum.contextAt A j) :=
    (Equal.binary .nodeCode (.refl receiver) (.binary (Lists.transform Minimum.entryCode)
      (.fixed (.refl (indices j))) (.refl parameters))).src
  let τ : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  have q := Equal.binary .nodeCode (Equal.test τ receiver)
    (.binary (Lists.transform Minimum.entryCode) (.fixed (.refl (indices (j.subst σ))))
      (Equal.test τ parameters))
  refine ⟨h.compiled,(Equal.test σ h).trans (q.changeRight ?_).symm⟩
  intro A
  simp only [Minimum.contextAt,Minimum.receiver,Minimum.parameters,Minimum.rest,Exit.neg,
    push,Travel.pair,TreeScan.Library.Encode.val,Travel.mapped,indices,Term.subst_binary,
    Term.subst_zero,Term.subst_unary,Term.numeral]

open Script.Scan

theorem readGate (k f j v pc l w u ctx xs ann refs : Term n) :
    let row := Mixed.item k f j v pc l w u ctx xs ann refs
    let ns := Env.nums w
    Der (fun A => .imp (.eq (.unary (Minimum.Gate.code A) row) .one)
      (.conj (.eq f (field Minimum.question A)) (.conj (.eq (fst w) (.numeral 2))
        (.conj (.eq ns (TreeScan.push (hd ns) (tl ns))) (.eq ctx (box (hd ns) A)))))) := by
  let σ := Minimum.Gate.values f w ctx
  let m := Env.nums (.var (n := 3) 1)
  have fixed (x : Term 3) : Reads σ (fun _ => Test.term x) (fun _ => x.subst σ) :=
    .fixed (Test.termEq σ x)
  have r := four σ (openGate k f j v pc l w u ctx xs ann refs) (fixed (.var 0))
    (questionAt σ) (fixed (fst (.var 1))) (fixed (.numeral 2)) (fixed m)
    (fixed (TreeScan.push (hd m) (tl m))) (fixed (.var 2)) (contextAt σ (hd m))
  simp only [σ,Minimum.Gate.values,m,Env.nums,hd,tl,TreeScan.push,fst,Term.numeral,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst,Fin.cases_zero] at r
  exact r

end GateTest
end TimeTravelZF.Arithmetic.Certificate.Majorant
