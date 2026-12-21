import TimeTravelZF.CertificatePathBinding

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

variable {g : Term n}

def byIndex (A : Term n → Term n) (i : Term n)
    (move : ∀ {Γ : List (Formula n)} {a b : Term n}, Proof Γ (.eq a b) → Proof Γ (.eq (A a) (A b)))
    (l : Row Δ w g (A .zero)) (r : Row Δ w g (A (.unary .succ (.unary .pred i)))) :
    Row Δ w g (A i) := by
  refine ⟨.ternary .ifZero i l.code r.code, casesOf (zeroCases i) ?_ ?_⟩
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := .logical (.premise .zero)
    have q := (mapThree .ifZero e (.refl l.code) (.refl r.code)).eqTrans (zeroBranch _ _)
    exact (mapOne (course Base.proofStep) q).eqTrans ((PRA.under _ l.check).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (move e).symmEq)))
  · have e : Proof (.eq i (.unary .succ (.unary .pred i)) :: Δ)
        (.eq i (.unary .succ (.unary .pred i))) := .logical (.premise .zero)
    have q := (mapThree .ifZero e (.refl l.code) (.refl r.code)).eqTrans (succBranch _ _ _)
    exact (mapOne (course Base.proofStep) q).eqTrans ((PRA.under _ r.check).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (move e).symmEq)))

def binding (x y i : Term n) :=
  equals (projected i .zero (packed x y)) (suspended i x y)

def coherent (v : Admissible Δ σ w) (G : Ambient Δ w) (i : Term n) :
    Row Δ w (G.tail 0) (binding (σ 0 0) (σ 0 1) i) := by
  let x := σ 0 0
  let y := σ 0 1
  refine byIndex (binding x y) i ?_ ?_ ?_
  · intro Γ a b e
    have p := mapTwo Projected.termP (mapTwo .nodeCode (.refl .zero) e) (.refl .zero)
    have q := mapTwo Projected.termP (mapTwo .nodeCode (.refl .zero) e) (.refl .one)
    exact pairMove 1 (Template.Root.congr (.inst (packed x y)) .zero p)
      (Template.Root.congr (.inst x) .zero (Template.Root.congr (.inst y) .one q))
  · exact (first v G).cast (pairMove 1 (rootRead _ _).symmEq (newest x y).symmEq)
  · exact (later v G (.unary .pred i)).cast (pairMove 1 (rootRead _ _).symmEq
      (previousRead v _).symmEq)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path