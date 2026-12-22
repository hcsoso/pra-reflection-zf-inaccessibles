import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructuralApply
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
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

open Inaccessible.Induction.Transfer
open Template (pairMove)
variable {W G U V X B : Term 2} {σ : Slots 2 31}
def raiseClash (room : FixedLookup.Room S) (p q : Program 3) (x : Term n) :
    Procedure S [] (.imp (nonzeroTerm x)
      (.imp (Kind.clash.accepts x) (TreeScan.accepted (FixedBook.full p q) x))) := by
  let Γ := [Kind.clash.accepts x,nonzeroTerm x]
  let s := room.book.room.scan
  let y := Term.unary (TreeScan.scan clashRule) (TreeScan.lhs x)
  let z := Term.unary (TreeScan.scan clashRule) (TreeScan.rhs x)
  let τ : Fin 5 → Term n := Fin.cases x (Fin.cases .zero (Safe.args3 .zero y z))
  have l : Procedure S Γ ((stable clashRule).subst τ) :=
    .fixed τ (FixedLookup.clash _ _ _ _ _) room.clash
  simp only [FixedLookup.stable,FixedLookup.independent,Lift.rises,Formula.subst,Term.subst_ternary,Term.subst_one,Term.subst] at l
  have a : Procedure S Γ (TreeScan.accepted clashRule x) :=
    Procedure.chainEq s.wide (openScan s clashRule x (.logical (.premise (.succ .zero))))
      (l.impElim (.logical (.premise .zero)))
  have v := (clashToReader s room.clash p x).impElim a
  exact .impIntro (.impIntro (Lift.accepts s q (Lift.accepts s FixedBook.listRule v)))

def clashAt (room : FixedLookup.Room S) (good : S.Good Γ)
    (env : Proof Γ (envOk W G)) (v : Proof Γ (expression W U)) (p q r : Program 3)
    (cap : need .clash ≤ S.arity) (nz : Proof Γ (nonzeroTerm (TreeScan.lhs X)))
    (h : Proof Γ (Kind.clash.accepts (TreeScan.lhs X))) :
    HistoryRow L Γ W G (S.form (direct (vector U X))
      (TreeScan.accepted (assembled p q r) (.var 2))) := by
  let τ := vector U X
  have gt := room.book.room.scan.wide
  let lit := Main.alive env nz
  let live : Row Γ W G (S.form (direct τ) (nonzeroTerm (.var 2))) :=
    lit.cast (pairMove 3 (pairMove 1 (.refl _)
      (S.staticTerm τ .zero (Nat.lt_trans (by decide : 0 < 3) gt))) (.refl _))
  have fixed := (Nat.max_le.mp (Nat.max_le.mp cap).2).2
  let chk := (evaluate .clash τ 2 env (x := TreeScan.lhs X) rfl h).cast
    (S.staticForm (direct τ) (Kind.clash.accepts (.var 2)) fixed)
  let rule := (raiseClash room (inner p q) r (.var (n := 4) 2)).run good
    (directValid (valid X v)) (fromEnv env)
  exact ((rule.history L).apply (live.history L)).apply (chk.history L)

def needed (b : Bool) (x : Term n) := if b then nonzeroTerm x else Formula.eq .one .one
def tip (k : Kind) (x : Term n) :=
  match k with
  | .inst => Kind.clash.accepts (TreeScan.lhs x)
  | _ => Formula.eq .one .one
def condition (k : Kind) (x : Term n) :=
  Formula.conj (k.accepts x) (.conj (needed k.needL (TreeScan.lhs x))
    (.conj (needed k.needR (TreeScan.rhs x)) (tip k x)))
theorem qf (k : Kind) (x : Term n) : QuantifierFree (condition k x) := by
  have N (b : Bool) (y : Term n) : QuantifierFree (needed b y) := by
    cases b
    · exact .eq _ _
    · exact .imp (.eq _ _) .falsum
  refine .conj (.eq _ _) (.conj (N _ _) (.conj (N _ _) ?_))
  cases k <;> exact .eq _ _
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer