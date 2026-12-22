import TimeTravelZF.CertificateSessionMinimumSeedWalkRoot
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan (tagTerm joinCode)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked (normalized combine)
variable {n : Nat} {Δ : List (Formula n)} {w g r s u v d a b c e x y : Term n}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200

open SourceProgram (value valueOk)
open SourceProgram.Checked.AllowanceRead (target)
open TermLink (raiseMove raiseTag raisePair raiseOk standardTag standardMove)
open Bounds (inForm inAtom inTerm)
open Translation (split)
open Script.Scan (needLive)
variable {m : Term n}

open Uniform
open Uniform.Fields.SeedInput
open Uniform.Fields.Root (frame vectors)
open ClaimCode.Operand.Closure.Archive.Descent (agreesAt)
open ClaimCode.Matching (numbers)
open TreeScan.Travel.Inputs.Archive.Links (sourceF)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
set_option maxHeartbeats 450000
set_option pp.maxSteps 120

theorem sourceExpr {j : Nat} (τ : Fin j → Term n) (t : Term j) :
    Pattern.expr τ (sourceF t) = Pattern.expr (fun _ : Fin 1 => Pattern.expr τ t) (sourceF (.var 0)) := rfl

def assembleRoot {g x : Term 2} (ctx : Proof hypotheses (envOk (.unary .succ width) g))
    (hx : Proof hypotheses (expression (.unary .succ width) x))
    (ha : Proof hypotheses (expression (.unary .succ width) (Walk.raised 1 actualCode)))
    (src : Row hypotheses (.unary .succ width) g
      (equals (Pattern.expr (fun _ : Fin 1 => x) (sourceF (.var 0))) (Walk.raised 1 actualCode))) :
    Row hypotheses (.unary .succ width) g
      (agreesAt x (frame (.var 0)) (SourceProgram.value (.var 1))) := by
  let t := SourceProgram.value (Term.var (n := 2) 1)
  let a := Walk.raised 1 actualCode
  let f := frame (Term.var (n := 2) 0)
  let τ : Fin 4 → Term 2 := Fin.cases x (Fin.cases a (Fin.cases t (Fin.cases f Fin.elim0)))
  have le : Proof hypotheses (lower (.unary .succ width) (.unary .succ width)) := withinOf (addZero _)
  have valid : ∀ i, Proof hypotheses (expression (.unary .succ width) (τ i)) :=
    Fin.cases hx (Fin.cases ha (Fin.cases (valueOk _ _) (Fin.cases (vectors ctx (m := .var 0) le).conjLeft
      (fun j => Fin.elim0 j))))
  have hu := Pattern.exprProof τ valid (TreeScan.Env.nums (frameOf (.var 0)))
  exact fromWalk (τ := τ) ctx valid src (closeLink ctx hu τ)

def agreementRow (z : Uniform.Fields) (k : Nat) {g : Term 2}
    (ctx : Proof hypotheses (envOk (.unary .succ width) g)) :
    Row hypotheses (.unary .succ width) g
      (agreesAt (newTicket z k) (frame (.var 0)) (SourceProgram.value (.var 1))) := by
  have src := Template.Standard.applyFixed (directValid ((withFormulaOk z k).valid 1))
    (fromEnv ctx) (rootSource k)
  change Row _ _ _ (equals (Pattern.expr (withFormula z k 1) (sourceF (rootTicket k)))
    (withFormula z k 1 0)) at src
  rw [sourceExpr] at src
  exact assembleRoot ctx (newTicketOk z k) ((withFormulaOk z k).valid 1 0) src

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
