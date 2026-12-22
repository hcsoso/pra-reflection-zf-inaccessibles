import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralLiteral
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)

namespace Structural
open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.Prune (branch)
open FixedBook (full)
open Slot (registerNode registerContext)
open Inaccessible.Induction.Transfer.Index (legacy)
open Script.Scan (nonzeroTerm)
open TreeScan (ctx argument)
variable {x y z l r a b u g : Term n} {S : Slot 2}
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan
set_option maxHeartbeats 250000

open Template (pairMove)
variable {W G U V X B : Term 2} {p q r : Program 3} {τ : Fin 4 → Term 2}
def edge (b : Bool) (e x : Term n) := if b then
    Formula.conj (nonzeroTerm x) (Lookup.occurs (Route.paths (Evaluation.lower e)) (Evaluation.lower e) x)
  else Formula.eq .one .one

def active (room : ScanTable.Space S) (good : S.Good Γ)
    (tb : Proof Γ (TreeSyntax.ok B)) (mark : S.compiled Γ (PathCode.table B) r)
    (env : Proof Γ (envOk W G)) (valid : ∀ i, Proof Γ (expression W (τ i)))
    (p q : Program 3) (i : Fin 4) (e : τ i = target X) (b : Bool) (h : Proof Γ (edge b B X)) :
    HistoryRow L Γ W G (S.form (direct τ) (obligation b (assembled p q r) (.var i))) := by
  have gt := room.wide
  cases b with
  | false =>
    have id : Procedure S (m := 4) [] (.eq .one .one) := .small gt (.refl _)
    exact (id.run good (directValid valid) (fromEnv env)).history L
  | true =>
    let f := assembled p q r
    let y := Term.unary (TreeScan.scan f) (TreeScan.lhs (Term.var i))
    let z := Term.unary (TreeScan.scan f) (TreeScan.rhs (Term.var i))
    let atE := S.exprOk good τ valid
    have a : Proof Γ (.eq (target X) (τ i)) := by rw [e]; exact .refl _
    let pass := Positive.hitAt tb env (atE y) (atE z) h.conjRight
    have j := Safe.align (a := τ i) (b := S.expr τ y) (c := S.expr τ z) gt mark
    let hit : Row Γ W G (S.form (direct τ) (Main.loaded p q r (.var i))) :=
      pass.cast ((Safe.Bundle.mapHit (.refl _) a (.refl _) (.refl _)).eqTrans j)
    let lit := Main.alive env h.conjLeft
    let nz : Row Γ W G (S.form (direct τ) (nonzeroTerm (.var i))) :=
      lit.cast (pairMove 3 (pairMove 1 a
        (S.staticTerm τ .zero (Nat.lt_trans (by decide : 0 < 3) gt))) (.refl _))
    let rule := (awaken room p q r (.var i)).run good (directValid valid) (fromEnv env)
    exact ((rule.history L).apply (nz.history L)).apply (hit.history L)

def need (k : Kind) :=
  max (Slot.formulaPeak keepSchema + 1)
    (max (Slot.formulaPeak k.sourceSchema + 1)
      (Slot.formulaPeak (k.accepts (.var (n := 4) 1)) + 1))

def derive (k : Kind) (cap : need k ≤ S.arity) (room : ScanTable.Space S) (good : S.Good Γ)
    (env : Proof Γ (envOk W G)) (v : Proof Γ (expression W U))
    (src : HistoryRow L Γ W G (S.form (direct (vector U X)) (Bridge.source q (.var 0))))
    (more : HistoryRow L Γ W G (S.form (direct (vector U X)) (remainingThree q (.var 0))))
    (h : Proof Γ (k.accepts X))
    (left : HistoryRow L Γ W G (S.form (direct (vector U X)) (obligation k.needL q (.var 2))))
    (right : HistoryRow L Γ W G (S.form (direct (vector U X)) (obligation k.needR q (.var 3)))) :
    HistoryRow L Γ W G (Assembly.neg (equals (S.expr (vector U X) (registerNode (.var 0))) (target X))) := by
  unfold need at cap
  obtain ⟨small,s,a⟩ := (show _ ∧ _ ∧ _ by simpa only [Nat.max_le] using cap)
  have gt := room.wide
  let τ := vector U X
  let pre := (evaluate k τ 1 env (x := X) rfl h).cast
    (S.staticForm (direct τ) (k.accepts (.var 1)) a)
  let pf := solve gt small k s q (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
  let row := (pf.run good (directValid (valid X v)) (fromEnv env)).history L
  let j := ((row.apply src).apply more).apply (pre.history L)
  let z := (j.apply ((leftAt (S := S) gt env U X).history L)).apply
    ((rightAt (S := S) gt env U X).history L)
  exact (z.apply left).apply right
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer