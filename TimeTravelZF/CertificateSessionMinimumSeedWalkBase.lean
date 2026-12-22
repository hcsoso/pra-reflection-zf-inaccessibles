import TimeTravelZF.CertificateSessionMinimumSeedWalkResult
import TimeTravelZF.CertificateSessionMinimumSeedAnswerRoot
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
set_option maxHeartbeats 350000
set_option pp.maxSteps 140
set_option maxRecDepth 5200

open SourceProgram (value valueOk)
open SourceProgram.Checked.AllowanceRead (target)
open TermLink (raiseMove raiseTag raisePair raiseOk standardTag standardMove)
open Bounds (inForm inAtom inTerm)
open Translation (split)
open Script.Scan (needLive)
variable {m : Term n}

open TreeScan.Travel.Inputs.Archive.Links
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open ClaimCode.Operand.Closure.Archive.Descent (agreesAt claimLink)
open ClaimCode.Matching (numbers)

def sourceMatch (h : Proof Δ (.eq (sourceF x) a))
    (l : Proof Δ (link a b (TreeScan.Env.nums (frameOf x)) (TreeScan.Env.nums y) .zero a b)) :
    Proof Δ (claimLink x y b) :=
  let z := finish l
  .conjIntro (join (formulaEq h) z.conjLeft)
    ((mapTwo (TreeScan.Library.Partial.Walk.run true) h (.refl _)).eqTrans z.conjRight)

def rootLaw : Proof (n := 4) [] (.imp (.eq (sourceF (.var 0)) (.var 1))
    (.imp (link (.var 1) (.var 2) (TreeScan.Env.nums (frameOf (.var 0)))
      (TreeScan.Env.nums (.var 3)) .zero (.var 1) (.var 2))
      (claimLink (.var 0) (.var 3) (.var 2)))) :=
  .impIntro (.impIntro (sourceMatch (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def apply2 {j : Nat} {A B D : Formula j} {τ : Fin j → Term n}
    (ctx : Proof Δ (envOk w g)) (ok : ∀ i, Proof Δ (expression w (τ i)))
    (law : Proof [] (.imp A (.imp B D)))
    (h : Row Δ w g (Pattern.form (direct τ) A))
    (l : Row Δ w g (Pattern.form (direct τ) B)) :
    Row Δ w g (Pattern.form (direct τ) D) := by
  let V := directValid ok
  let f := Template.Standard.applyFixed V (fromEnv ctx) law
  let p := applyRow ctx (Pattern.formProof V.valid (.imp B D)) f.check h.check
  exact ⟨_,applyRow ctx (Pattern.formProof V.valid D) p l.check⟩

open Uniform.Fields.SeedInput (numeralAt)

def atZero (s u v : Term n) (h : Proof Δ (.eq a x)) (l : Proof Δ (.eq d e)) :
    Proof Δ (.eq (linked a s u v d a s) (linked x s u v e x s)) := by
  have p : ∀ i, Proof Δ (.eq (args a s u v d a s i) (args x s u v e x s i)) :=
    Fin.cases h (Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _)
      (Fin.cases l (Fin.cases h (Fin.cases (.refl _) (fun j => Fin.elim0 j)))))))
  apply moveQF _ p
  repeat first | apply QuantifierFree.conj | apply QuantifierFree.imp | apply QuantifierFree.eq

open Uniform
open Uniform.Fields.SeedInput
open Uniform.Fields.Root (frame vectors)


def fromWalk {τ : Fin 4 → Term n} (ctx : Proof Δ (envOk w g))
    (valid : ∀ i, Proof Δ (expression w (τ i)))
    (src : Row Δ w g (Pattern.form (direct τ) (.eq (sourceF (.var 0)) (.var 1))))
    (l : Row Δ w g (linked (τ 1) (τ 2) (Pattern.expr τ (TreeScan.Env.nums (frameOf (.var 0))))
      (numbers (τ 3)) (Pattern.expr τ .zero) (τ 1) (τ 2))) :
    Row Δ w g (agreesAt (τ 0) (τ 3) (τ 2)) := by
  have out := apply2 (τ := τ) ctx valid rootLaw src l
  exact out

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
