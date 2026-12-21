import TimeTravelZF.CertificateQuoteGround

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


open Template (Row Ambient)

def tagIn (j : Nat) : Formula 4 :=
  .eq (.var 1) (.binary .nodeCode (.binary (Source.Quote.lit j) (.var 0) (.var 0)) (.var 2))

def tagOut (j : Nat) : Formula 4 :=
  .eq (.var 1) (.binary .nodeCode (.numeral j) (.var 3))

def normalizeProof (j : Nat) :
    Proof [] (.imp (tagIn j) (.imp (.eq (.var 2) (.var 3)) (tagOut j))) := by
  let Γ : List (Formula 4) := [.eq (.var 2) (.var 3), tagIn j]
  have h : Proof Γ (tagIn j) := .logical (.premise (.succ .zero))
  have lit := constantAt (Δ := Γ) j (slots (.var 0) (.var 0))
  exact .impIntro (.impIntro (h.eqTrans (mapTwo .nodeCode lit (.logical (.premise .zero)))))

def normalized (j : Nat) (z y : Term n) :=
  Pattern.form (tagSlots z zeroCode y) (tagOut j)

def normalize (G : Ambient Δ w) (j : Nat)
    (hz : Ground Δ z) (hx : Ground Δ x) (hy : Ground Δ y)
    (l : Row Δ w (G.tail 0) (equals z (tagValue j x)))
    (r : Row Δ w (G.tail 0) (equals x y)) :
    Row Δ w (G.tail 0) (normalized j z y) := by
  have v := tagValid hz hx hy w
  have p := Template.Standard.applyFixed v G (normalizeProof j)
  have target := Pattern.formProof v.valid (tagOut j)
  have mid := Pattern.formProof v.valid (.imp (.eq (.var 2) (.var 3)) (tagOut j))
  have ctx := G.valid 0
  have q := applyRow ctx mid p.check l.check
  have eq : Pattern.form (tagSlots z x y) (tagOut j) = normalized j z y := by
    have e : ∀ i : Nat, Pattern.expr (tagSlots z x y 0) (.numeral i) =
        Pattern.expr (tagSlots z zeroCode y 0) (.numeral i) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        change successorCode (Pattern.expr (tagSlots z x y 0) (.numeral i)) =
          successorCode (Pattern.expr (tagSlots z zeroCode y 0) (.numeral i))
        rw [ih]
    change equals z (combine (program .nodeCode) (Pattern.expr (tagSlots z x y 0) (.numeral j)) y) =
      equals z (combine (program .nodeCode) (Pattern.expr (tagSlots z zeroCode y 0) (.numeral j)) y)
    rw [e]
  rw [← eq]
  exact ⟨_,applyRow ctx target q r.check⟩

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked