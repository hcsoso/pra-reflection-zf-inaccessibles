import TimeTravelZF.CertificateSessionMinimumRebuildCode
import TimeTravelZF.CertificateGateSchema
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastOutput

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumRebuildCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree
open TreeScan.Travel.Inputs TreeScan.Travel.Inputs.Archive.Links
open Library.Encode (val)
open Source.Quote (form)
open GateCode (Generates)
open Pattern (eval consEval numeralEval)
open Scan (cons)
open Inaccessible.Induction.Transfer
open Depth.Ledger
variable {n m : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option pp.maxSteps 140

def Produces (p : Aux.F → Term m) :=
  ∃ x : Term 1, ∀ A, Pattern.eval (Descend.single (formulaCode A)) x = term (p A)

namespace Produces
variable {p q r : Aux.F → Term m}

theorem fixed (t : Term m) : Produces (fun _ => t) :=
  ⟨.numeral (term t),fun _ => numeralEval _ _⟩

theorem compiled (h : Produces p) : Generates (fun A => Test.term (p A)) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨.unary CompileTerm.compiler x,fun A => CompileTerm.applied _ (hx A)⟩

theorem binary {f : Aux.F → Program 2} (hf : Generates f) (hp : Produces p) (hq : Produces q) :
    Produces (fun A => Term.binary (f A) (p A) (q A)) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  refine ⟨cons (.numeral 1) (cons (.numeral 2) (cons u (cons x (cons y (.numeral 0))))),fun A => ?_⟩
  simp only [consEval,numeralEval,hu,hx,hy]
  rfl

theorem bin (f : Program 2) (hp : Produces p) (hq : Produces q) :
    Produces (fun A => Term.binary f (p A) (q A)) :=
  binary (Generates.fixed _) hp hq

theorem unary {f : Aux.F → Program 1} (hf : Generates f) (hp : Produces p) :
    Produces (fun A => Term.unary (f A) (p A)) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨x,hx⟩ := hp
  refine ⟨cons (.numeral 1) (cons (.numeral 1) (cons u (cons x (.numeral 0)))),fun A => ?_⟩
  simp only [consEval,numeralEval,hu,hx]
  rfl

theorem quote {f : Aux.F → Program 2} (hf : Generates f) :
    Produces (fun A => val (n := m) (f A)) := binary hf (fixed _) (fixed _)

theorem quoted : Produces (fun A => val (n := m) (form A)) :=
  quote (Generates.quoted (x := .var 0) (fun _ => rfl))

theorem tagged (i : Nat) (hp : Produces p) : Produces (fun A => tagTerm i (p A)) :=
  bin .nodeCode (fixed _) hp

theorem question : Produces (fun A => Minimum.question (n := m) A) :=
  tagged 11 (quote (Generates.quoted (fun A => GateCode.lowerEq A (x := .var 0) rfl)))

theorem goal : Produces (fun A => Minimum.goal (n := m) A) := by
  apply tagged 11
  apply quote
  apply Generates.quoted (x := cons (.numeral 9) (.binary .pairCode (.var 0)
    (cons (.numeral 8) (cons (.numeral 11) (GateCode.lower (.var 0))))))
  intro A
  have h : Pattern.eval (Descend.single (formulaCode A)) (.var 0) = formulaCode A := rfl
  rw [consEval,numeralEval,TupleCode.binaryEval,h,consEval,numeralEval,consEval,numeralEval,
    GateCode.lowerEq A h,eval_pairCode]
  rfl

theorem rebuild (hv : Produces p) (ha : Produces q) (hc : Produces r) :
    Produces (fun A => NumericLift.rebuild A (p A) (q A) (r A)) := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨y,hy⟩ := ha
  obtain ⟨z,hz⟩ := hc
  refine ⟨.binary MenuSub.applyList (.unary build (.var 0))
    (cons x (cons y (cons z .zero))), fun A => ?_⟩
  let ρ := Descend.single (formulaCode A)
  have l : Pattern.eval ρ (cons x (cons y (cons z .zero))) = listCode term [p A,q A,r A] := by
    rw [consEval,consEval,consEval,hx,hy,hz]
    rfl
  have h : Pattern.eval ρ (.unary build (.var 0)) = term (template A) := by
    rw [GroupCode.unaryEval]
    exact exactCode A
  rw [TupleCode.binaryEval,h,l,plug]

end Produces

end TimeTravelZF.Arithmetic.Certificate.MinimumRebuildCode
