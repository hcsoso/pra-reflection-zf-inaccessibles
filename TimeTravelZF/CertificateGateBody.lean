import TimeTravelZF.CertificateGateCode

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.GateCode
open Program Stopping PRLogic
open Inaccessible.Induction.Transfer
open Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Pattern (eval consEval numeralEval)
open Scan (cons)
open Aux Aux.Replay.Numeric
open TreeScan.Travel.Inputs
open TupleCode (binaryEval)
open Source.Quote (form)

variable {m : Nat}

def Generates (p : Aux.F → Program m) :=
  ∃ x : Term 1, ∀ A, eval (Descend.single (formulaCode A)) x = program (p A)

namespace Generates
variable {p q u v : Aux.F → Program m}

theorem fixed (g : Program m) : Generates (fun _ => g) :=
  ⟨.numeral (program g),fun _ => numeralEval _ _⟩

theorem cond (a : Generates p) (b : Generates q) (c : Generates u) (d : Generates v) :
    Generates (fun A => ifLt (p A) (q A) (u A) (v A)) := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,i⟩ := b
  obtain ⟨z,j⟩ := c
  obtain ⟨w,k⟩ := d
  exact ⟨less x y z w,fun A => lessEq (h A) (i A) (j A) (k A)⟩

theorem equal (a : Generates p) (b : Generates q) :
    Generates (fun A => equalP (p A) (q A)) :=
  cond a b (fixed _) (cond b a (fixed _) (fixed _))

theorem meet (a : Generates p) (b : Generates q) :
    Generates (fun A => andP (p A) (q A)) :=
  cond a (fixed _) (fixed _) (cond a (fixed _) b (fixed _))

theorem binary {f : Aux.F → Program 2} (h : Generates f)
    (a : Generates p) (b : Generates q) :
    Generates (fun A => (f A).apply₂ (p A) (q A)) := by
  obtain ⟨x,r⟩ := h
  obtain ⟨y,s⟩ := a
  obtain ⟨z,t⟩ := b
  refine ⟨app 2 x (cons y (cons z (.numeral 0))),fun A => ?_⟩
  simp only [app,consEval,numeralEval,r,s,t,apply₂,program,args]

theorem term {f : Aux.F → Program 2} {a b : Aux.F → Term m}
    (h : Generates f) (ha : Generates (fun A => Test.term (a A)))
    (hb : Generates (fun A => Test.term (b A))) :
    Generates (fun A => Test.term (Term.binary (f A) (a A) (b A))) :=
  binary h ha hb

theorem value {f : Aux.F → Program 2} (h : Generates f) :
    Generates (fun A => Test.term (TreeScan.Library.Encode.val (n := m) (f A))) :=
  term h (fixed (Test.term (.zero : Term m))) (fixed (Test.term (.zero : Term m)))

theorem quoted {g : Aux.F → Aux.F} {x : Term 1}
    (h : ∀ A, eval (Descend.single (formulaCode A)) x = formulaCode (g A)) :
    Generates (fun A => form (g A)) :=
  ⟨AddressCode.quoted x,fun A => AddressCode.quotedValue (h A)⟩
end Generates

def lower (x : Term 1) :=
  cons (.numeral 9) (.binary .pairCode
    (.numeral (formulaCode (.lt (.var 0) (.var 1)))) (BinderCode.raiseN x))

theorem lowerEq (A : Aux.F) {x : Term 1} (h : eval (Descend.single (formulaCode A)) x = formulaCode A) :
    eval (Descend.single (formulaCode A)) (lower x) = formulaCode (Minimum.lowerBody A) := by
  rw [lower,consEval,numeralEval,binaryEval,numeralEval,BinderCode.raiseNEq h,eval_pairCode,
    Minimum.lowerBody,formulaCode,formulaCode,formulaCode]

def least (x : Term 1) :=
  cons (.numeral 11) (cons (.numeral 9) (.binary .pairCode x (cons (.numeral 8) (cons (.numeral 11) (lower x)))))

theorem leastEq (A : Aux.F) :
    eval (Descend.single (formulaCode A)) (least (.var 0)) = formulaCode (leastNumber A) := by
  have h : eval (Descend.single (formulaCode A)) (.var 0) = formulaCode A := rfl
  rw [least,consEval,numeralEval,consEval,numeralEval,binaryEval,h,consEval,numeralEval,
    consEval,numeralEval,lowerEq A h,eval_pairCode]
  rw [leastNumber,formulaCode,formulaCode,formulaCode,formulaCode]
  rfl

theorem receiverBody (A : Aux.F) :
    eval (Descend.single (formulaCode A)) (.unary LiftNumber.number (least (.var 0))) =
      formulaCode (leastNumber A).liftN := by
  rw [GroupCode.unaryEval,leastEq]
  exact LiftNumber.numberEq _

end TimeTravelZF.Arithmetic.Certificate.GateCode