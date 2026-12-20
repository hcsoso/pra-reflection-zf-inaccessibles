import TimeTravelZF.CertificateRootSlots

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Layout
open Program Stopping PRLogic PRA Scan Assembly Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible Inaccessible.Induction Inaccessible.Induction.Provenance
open Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
variable {n m r : Nat} {Δ : List (Formula n)}

open TreeScan.Travel.Reindex (compiledTable)
variable {u : Nat → Term 2}

def propertyCode (k : Nat) (u : Nat → Term 2) (A : Formula 29) :=
  cons (.numeral 5) (Pattern.form (slotsFor k u) A)

def propertyOk {Γ : List (Formula 2)} {w : Term 2} (k : Nat)
    (ok : ∀ d, Proof Γ (expression (Pattern.width w d) (u d))) (A : Formula 29) :
    Proof Γ (well (.unary .succ w) (propertyCode k u A)) :=
  exOk (Pattern.formProof (slotsOk k ok) A)

theorem propertyEval (k m : Nat) (M : Model) (scanner : Program 3) (test : Program 1)
    (p b : Term n)
    (h : ∀ d, Pattern.eval (two m M.sentence.code) (u d) = term (Pattern.up p d)) :
    Pattern.eval (two m M.sentence.code) (propertyCode k u (scheme k M scanner test)) =
      formula (Full.family M scanner p test M.sentence k (History.header (M.input k p))
        (compiledTable (M.program k) p) b).property := by
  rw [property,formula,propertyCode,Pattern.consEval,Pattern.numeralEval,
    Pattern.formEval _ _ _ (slotsMatch k m M p h)]

end TimeTravelZF.Arithmetic.Certificate.Layout