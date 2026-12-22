import TimeTravelZF.CertificateSessionMinimumSeedWalkBase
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

def rootLink {m x u g : Term n}
    (ok : Proof Δ (Uniform.admissible m x)) (ctx : Proof Δ (envOk (wide m) g))
    (hu : Proof Δ (expression (wide m) u)) :
    let a := Walk.raised 1 (translated x .zero)
    let b := SourceProgram.value x
    Row Δ (wide m) g (linked a b u (numbers (frame m)) (target .zero) a b) :=
  Task.rootRow ok ctx hu (raiseOk (actualProof ok)) (valueOk x _)

def closeLink {g u : Term 2} (ctx : Proof hypotheses (envOk (.unary .succ width) g))
    (hu : Proof hypotheses (expression (.unary .succ width) u)) (τ : Fin 4 → Term 2) :
    let a := Walk.raised 1 actualCode
    let b := SourceProgram.value (.var (n := 2) 1)
    Row hypotheses (.unary .succ width) g
      (linked a b u (numbers (frame (.var 0))) (Pattern.expr τ .zero) a b) := by
  intro a b
  have ok : Proof hypotheses (Uniform.admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  have e := atZero b u (numbers (frame (.var 0))) (raiseMove actualCodeEq.symmEq)
    (numeralAt τ 0).symmEq
  exact Row.cast (rootLink ok ctx hu) e

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
