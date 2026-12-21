import TimeTravelZF.CertificatePathCongruence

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

def packed (x y : Term n) := SourceProgram.Checked.combine (program .pairCode) x y

def first (v : Admissible Δ σ w) (G : Ambient Δ w) :
    Row Δ w (G.tail 0) (equals (component .zero (packed (σ 0 0) (σ 0 1))) (σ 0 0)) := by
  have h : Row Δ w (G.tail 0) (equals (unary .leftCode (packed (σ 0 0) (σ 0 1))) (σ 0 0)) :=
    by
      have p := Template.Standard.applyFixed v G (pairFields.left (.var 0) (.var 1))
      simp only [Pattern.form, Pattern.expr, Term.binary, Term.unary, Pattern.args, Fin.cases_zero,
        Fin.cases_succ] at p
      exact p
  exact h.cast (pairMove 1 (unaryMove .leftCode (dropZero _)).symmEq (.refl _))

def later (v : Admissible Δ σ w) (G : Ambient Δ w) (i : Term n) :
    Row Δ w (G.tail 0) (equals (component (.unary .succ i) (packed (σ 0 0) (σ 0 1)))
      (component i (σ 0 1))) := by
  let u : Term 2 := snd (.binary .pairCode (.var 0) (.var 1))
  have h : Row Δ w (G.tail 0) (equals (Pattern.expr (σ 0) u) (σ 0 1)) :=
    by
      have p := Template.Standard.applyFixed v G (pairFields.right (.var 0) (.var 1))
      simp only [Pattern.form, Pattern.expr, Term.binary, Term.unary, Pattern.args, Fin.cases_zero,
        Fin.cases_succ] at p
      exact p
  have s := fun t => Template.Standard.copyExpr (.inst t) .zero (σ 1) (σ 0)
    (fun l => v.stable.subst 0 0 (by decide) l t) u
  have r := congruence (G.valid 0) i (Pattern.exprProof _ (v.valid 0) u) (v.valid 0 1)
    (Pattern.exprProof _ (v.valid 1) u) (s _) (s _) h
  exact r.cast (pairMove 1 (unaryMove .leftCode (slide i (packed (σ 0 0) (σ 0 1)))).symmEq (.refl _))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path