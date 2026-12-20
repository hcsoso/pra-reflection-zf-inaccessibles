import TimeTravelZF.CertificateSymbolicGate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter
open Parameter.Slot (Ports)
open Inaccessible.Induction.Provenance
open FamilyCode (inspectAtom presence cost)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
variable (z : Fields) (k : Nat) (P : Ports)

def testOrdinary {m : Nat} {Γ : List (Formula m)} (j t b : Term m) :
    let Q := z.bind k P
    let d := Ports.controllerWidth k
    let q := Q.ordinaryChannel k d
    Procedure (Q.slots k d) Γ
      (Gates.relates (Service.dispatch q t) (.ternary (Service.test q) j t b)) :=
  Service.symbolicGate ((z.bind k P).room k _).wide _ j t b


variable (d : Nat)

def inspectionAgreement (h : requiredWidth ≤ d) (σ : Pattern.Slots 2 29) :
    let Q := z.bind k P
    Proof hypotheses (.eq (inspectAtom (RootCode.gate z.test) σ)
      ((Q.slots k d).form (Pattern.extend σ) (prior (Q.ordinaryChannel k d) (.var 0)))) := by
  let Q := z.bind k P
  have room := z.roomForSites k d P h
  have r : Slot.compiled (Q.slots k d) hypotheses (RootCode.gate z.test)
      (Q.ordinaryChannel k d) := by
    unfold Slot.compiled
    rw [Ports.ordinaryCode]
    exact .refl _
  have e := Slot.compiled.inspectSite room r
  have head := mapTwo .nodeCode (Proof.refl .one)
    (mapTwo .nodeCode (.refl (.numeral 2)) (mapTwo .nodeCode e
      (.refl (cons (Pattern.extend σ 0 0) (cons (Pattern.expr (Pattern.extend σ 0) .zero) .zero)))))
  exact Template.pairMove 1 head (.refl (Pattern.expr (Pattern.extend σ 0) .one))

def creditWidth := max requiredWidth (max (Slot.formulaPeak presence + 1) (Slot.formulaPeak cost + 1))

def creditAgreement (h : creditWidth ≤ d) (σ : Pattern.Slots 2 29) :
    let Q := z.bind k P
    Proof hypotheses (.eq (FamilyCode.credit σ (RootCode.gate z.test))
      ((Q.slots k d).form σ (solvent (Q.ordinaryChannel k d) (.var 10)))) := by
  let Q := z.bind k P
  let S := Q.slots k d
  have le : d ≤ S.arity := Nat.le_max_right _ _
  unfold creditWidth at h
  have i := z.inspectionAgreement k P d (by omega) σ
  have a := S.staticForm (Δ := hypotheses) (Pattern.extend σ) presence (by omega)
  have b := S.staticForm (Δ := hypotheses) (Pattern.extend σ) cost (by omega)
  dsimp only
  rw [solvent,Inaccessible.Induction.Stored.valid,atBalance]
  exact mapTwo .nodeCode (.refl (.numeral 4)) (Template.pairMove 3 a
    (Template.pairMove 3 (Template.pairMove 3 i (.refl bottom)) b))

def compiledCredit (h : creditWidth ≤ d) :
    let Q := z.bind k P
    (z.retained k).Fact k ((Q.slots k d).form (Layout.slotsFor k z.input)
      (solvent (Q.ordinaryChannel k d) (.var 10))) :=
  ((z.retained k).creditProof k).cast (z.creditAgreement k P d h (Layout.slotsFor k z.input))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
