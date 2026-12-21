import TimeTravelZF.CertificatePathCoherent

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

def firstBack (v : Admissible Δ σ w) (G : Ambient Δ w) :
    Row Δ w (G.tail 0) (equals (σ 0 0) (component .zero (packed (σ 0 0) (σ 0 1)))) := by
  have h : Row Δ w (G.tail 0) (equals (σ 0 0) (unary .leftCode (packed (σ 0 0) (σ 0 1)))) := by
    have p := Template.Standard.applyFixed v G (pairFields.left (.var 0) (.var 1)).symmEq
    simp only [Pattern.form, Pattern.expr, Term.binary, Term.unary, Pattern.args, Fin.cases_zero,
      Fin.cases_succ] at p
    exact p
  exact h.cast (pairMove 1 (.refl _) (unaryMove .leftCode (dropZero _)).symmEq)

def laterBack (v : Admissible Δ σ w) (G : Ambient Δ w) (i : Term n) :
    Row Δ w (G.tail 0) (equals (component i (σ 0 1))
      (component (.unary .succ i) (packed (σ 0 0) (σ 0 1)))) := by
  let u : Term 2 := snd (.binary .pairCode (.var 0) (.var 1))
  have h : Row Δ w (G.tail 0) (equals (σ 0 1) (Pattern.expr (σ 0) u)) := by
    have p := Template.Standard.applyFixed v G (pairFields.right (.var 0) (.var 1)).symmEq
    simp only [Pattern.form, Pattern.expr, Term.binary, Term.unary, Pattern.args, Fin.cases_zero,
      Fin.cases_succ] at p
    exact p
  have s := v.stable.subst 0 0 (by decide) 1
  have r := congruence (G.valid 0) i (v.valid 0 1) (Pattern.exprProof _ (v.valid 0) u)
    (v.valid 1 1) (s _) (s _) h
  exact r.cast (pairMove 1 (.refl _) (unaryMove .leftCode (slide i (packed (σ 0 0) (σ 0 1)))).symmEq)

def reversed (x y i : Term n) :=
  equals (suspended i x y) (projected i .zero (packed x y))

def coherentBack (v : Admissible Δ σ w) (G : Ambient Δ w) (i : Term n) :
    Row Δ w (G.tail 0) (reversed (σ 0 0) (σ 0 1) i) := by
  let x := σ 0 0
  let y := σ 0 1
  refine byIndex (reversed x y) i ?_ ?_ ?_
  · intro Γ a b e
    have p := mapTwo Projected.termP (mapTwo .nodeCode (.refl .zero) e) (.refl .zero)
    have q := mapTwo Projected.termP (mapTwo .nodeCode (.refl .zero) e) (.refl .one)
    exact pairMove 1 (Template.Root.congr (.inst x) .zero (Template.Root.congr (.inst y) .one q))
      (Template.Root.congr (.inst (packed x y)) .zero p)
  · exact (firstBack v G).cast (pairMove 1 (newest x y).symmEq (rootRead _ _).symmEq)
  · exact (laterBack v G (.unary .pred i)).cast (pairMove 1 (previousRead v _).symmEq
      (rootRead _ _).symmEq)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path