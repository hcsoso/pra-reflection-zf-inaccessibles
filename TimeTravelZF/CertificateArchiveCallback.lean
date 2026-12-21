import TimeTravelZF.CertificateArchiveAtoms
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
open Inaccessible.Induction
open NumericBridge.Tower (Site)
variable {n : Nat} {Δ : List (Formula n)} {G : Site n} {u f x c z a b t : Term n}
set_option maxHeartbeats 300000


open Template (Row)
open Path.ArithmeticRead (direct directValid)
open Path (unary fromEnv)
open SourceProgram (value valueOk)
variable {w g : Term n}

namespace Descent
variable {k : Nat} {r : Fin 6 → Term n}

open NumericBridge.Tower (target)
open Path.ArithmeticRead.Logic.Machine.Denied (Challenge)
open Path.ArithmeticRead.Logic.Machine (truth)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault
variable {i y : Term n}

def destination (G : Site n) (u f x c z a : Term n) :=
  Formula.conj (target G u f x c)
    (.conj (compatible a (tl f)) (agreement z u a (tl f)))

def reverse (h : Proof Δ (record G u f x c z (tagTerm 8 a))) :
    Proof Δ (destination G u f x c z a) := by
  have raw := h.conjRight.conjRight
  have eq := tagShape (Inspect.expose raw)
  have v := Parametric.relabel (.refl _) eq (.refl _) h.conjLeft.conjLeft
  have body := Proof.impElim (Cert.Vault.Dynamic.deniedLink raw h.conjRight.conjLeft) (headEq _ _)
  exact .conjIntro (.conjIntro (Nested.denial v) (Nested.surplus v))
    (.conjIntro (Signature.reverse (Links.join (Links.peel raw (headEq _ _)) (Links.formulaEq (tailEq _ _))))
      ((mapTwo (Partial.Walk.run true) (tailEq _ _).symmEq (.refl _)).eqTrans body))

def goal (k : Nat) :=
  destination (Laws.site k) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 12)

def callback (k : Nat) :
    Proof [] (.imp (Laws.input k) (.imp (.eq (.var 11) (tagTerm 8 (.var 12))) (goal k))) :=
  .impIntro (.impIntro (reverse (G := Laws.site k) (u := .var 6) (f := .var 7)
    (x := .var 8) (c := .var 9) (z := .var 10) (a := .var 12)
    (align (t := .var 11) (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def reply (k : Nat) (r : Fin 6 → Term n) (u f x c z a : Term n) :=
  Pattern.form (direct (args r u f x c z (value (cons .one a)) (value a) (value a))) (goal k)

def Ready.negative (d : Ready Δ w g k r u f x c z (cons .one a))
    (h : Challenge Δ w g z y i (cons .one a)) :
    Row Δ w g (reply k r u f x c z a) × Row Δ w g (Path.ArithmeticRead.Logic.Machine.truth a y) := by
  let v := d.toValid.admit (valueOk (cons .one a) w) (valueOk a w) (valueOk a w)
  have out := eliminate v d.ctx (callback k) (by rw [fixedInput]; exact d.found)
    (SourceProgram.Checked.negRow (fromEnv d.ctx) (needLive h.scope))
  exact (out,h.positive)

end Descent
end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Operand.Closure.Archive