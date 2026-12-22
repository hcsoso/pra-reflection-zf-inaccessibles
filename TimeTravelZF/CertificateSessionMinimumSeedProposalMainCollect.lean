import TimeTravelZF.CertificateSessionMinimumSeedProposalMainFacts
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 150000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open FixedLookup.NumberGate (truthAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.Prune (peel)
open FixedBook (full)
open Slot (registerNode registerContext)


open Dynamic.Session.PhysicalLaunch
open ProofPort (Stack statement stack)
open NumberSite.DynamicSite.Callback.MountedMenu (useBatch)
open MinimumFold.Pack (Expressible Frame)
open MinimumFold.Pack.ContextCode (Batch)
open Pattern (Slots)
open Uniform (hypotheses)
open Uniform.Fields.SeedScanner (Engines)
variable {F : Term 2 → Slot 2} {G : Term 2 → Term 2} {w : Term 2} {σ : Slots 2 31}
variable {L : HistoryInduction.Language} {d : Nat}



namespace ForEngine.Outer.Main
open Script.Scan
open Dynamic.Session
open TreeScan.Library
variable {t : Slot 2}

open Lowering
open Uniform.Fields.SeedScanner
open Template (Row HistoryRow)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
variable {g f l a b c : Term n}

open Template (pairMove)
open Safe (apply3)
open TreeScan.Travel.Inputs
open SourceProgram.Checked.AllowanceRead (target)
variable {Γ : List (Formula 2)} {A B C D E W U V : Term 2}


attribute [local irreducible] Arithmetic.Certificate.program
open Template.Standard (Admissible)
variable {g₀ : Term 2}

attribute [local irreducible] TreeScan.scan Reader.scanner
def shape (p : Program 3) (x g y z f l : Term 3) :=
  Formula.imp (UnaryRead.readAt p x g y z) (parsed x g f l)

def rendering (S : Slot 2) (τ : Fin 3 → Term 2) (x g y z f l : Term 3) :=
  six (S.expr τ x) (S.expr τ y) (S.expr τ z) (S.expr τ g) (S.expr τ f) (S.expr τ l)

def parseMove (ok : Room t) (gt : 3 < t.arity) (a : t.compiled Γ A p)
    (τ : Fin 3 → Term 2) (x g y z f l : Term 3) :
    let ρ := rendering t τ x g y z f l
    Proof Γ (.eq (arrow (reading A ρ) (output ρ))
      (t.form (direct τ) (shape p x g y z f l))) := by
  let ρ := rendering t τ x g y z f l
  have out := ok.parsedFits
  have ctx := ok.ctxFits
  have c := t.staticTerm (Δ := Γ) ρ (TreeScan.ctx (.var 0)) ctx
  have o := t.staticForm (Δ := Γ) (direct ρ) (parsed (.var 0) (.var 3) (.var 4) (.var 5)) out
  have h := Safe.align (a := ρ 0) (b := ρ 1) (c := ρ 2) gt a
  have j := pairMove 3 (pairMove 2 (pairMove 1 c (.refl (ρ 3))) h) o
  exact j
def readAt (ok : Room t) (gt : 3 < t.arity) (good : t.Good Γ)
    (a : Proof Γ (TreeSyntax.ok A)) (b : Proof Γ (TreeSyntax.ok B))
    (mark : t.compiled Γ (ScannerCode.closed A B) p)
    (ctx : Proof Γ (envOk W g₀)) (v : Proof Γ (expression W U)) (q : Program 3) :
    HistoryRow L Γ W g₀ (t.form (direct (Safe.args3 U (target (Evaluation.raw A)) (Positive.literal B)))
      (resultAt p q (.var 0) (.var 1) (.var 2))) := by
  let τ := Safe.args3 U (target (Evaluation.raw A)) (Positive.literal B)
  have valid : ∀ i, Proof Γ (expression W (τ i)) :=
    Fin.cases v (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (fun j => Fin.elim0 j)))
  let atE := t.exprOk good τ valid
  let x := registerNode (.var (n := 3) 0)
  let z := TreeScan.scan (Reader.scanner (inner p q))
  let r := interpret (L := L) a b
    ⟨ctx,atE x,atE (.unary z (TreeScan.lhs x)),atE (.unary z (TreeScan.rhs x))⟩
    (atE (registerContext (.var 0)))
  let mv := parseMove ok gt mark τ x (registerContext (.var 0))
    (.unary z (TreeScan.lhs x)) (.unary z (TreeScan.rhs x)) (.var 1) (.var 2)
  exact r.cast mv

def ctxWidth := Slot.formulaPeak (Formula.eq (TreeScan.ctx (.var (n := 3) 2)) (TreeScan.push (.var 1) .zero)) + 1

def load (gt : 3 < t.arity) (good : t.Good Γ)
    (b : Proof Γ (TreeSyntax.ok B)) (mark : t.compiled Γ (PathCode.table B) r)
    (ctx : Proof Γ (envOk W g₀)) (v : Proof Γ (expression W U))
    (f : Term 2) (p q : Program 3) :
    Row Γ W g₀ (t.form (direct (Safe.args3 U (target f) (Positive.literal B)))
      (loaded p q r (.var 2))) := by
  let τ := Safe.args3 U (target f) (Positive.literal B)
  have valid : ∀ i, Proof Γ (expression W (τ i)) :=
    Fin.cases v (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (fun j => Fin.elim0 j)))
  let atE := t.exprOk good τ valid
  let x := Term.var (n := 3) 2
  let z := TreeScan.scan (assembled p q r)
  let y := Term.unary z (TreeScan.lhs x)
  let w := Term.unary z (TreeScan.rhs x)
  have pass := Positive.atRoot b ctx (atE y) (atE w)
  have e := Safe.align (a := Positive.literal B) (b := t.expr τ y) (c := t.expr τ w) gt mark
  exact pass.cast e

def zeroMove (gt : 3 < t.arity) (τ : Fin 3 → Term 2) (x : Term 2) :
    Proof Γ (.eq (Pattern.expr (fun _ : Fin 1 => x) .zero) (t.expr τ .zero)) :=
  t.staticTerm τ .zero (Nat.lt_trans (by decide : 0 < 3) gt)

def derive (room : Slot.ScanRoom t) (ok : Room t) (small : ctxWidth ≤ t.arity) (good : t.Good Γ)
    (a : Proof Γ (TreeSyntax.ok A)) (b : Proof Γ (TreeSyntax.ok B))
    (mark : t.compiled Γ (ScannerCode.closed A B) p)
    (table : t.compiled Γ (PathCode.table B) r)
    (shape : Proof Γ (.eq (TreeScan.ctx (Evaluation.lower B)) (TreeScan.push (Evaluation.raw A) .zero)))
    (ctx : Proof Γ (envOk W g₀)) (v : Proof Γ (expression W U)) (q : Program 3) :
    HistoryRow L Γ W g₀ (t.form (direct (Safe.args3 U (target (Evaluation.raw A)) (Positive.literal B)))
      (precursor p q r (.var 0))) := by
  let τ := Safe.args3 U (target (Evaluation.raw A)) (Positive.literal B)
  have valid : ∀ i, Proof Γ (expression W (τ i)) :=
    Fin.cases v (Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (fun j => Fin.elim0 j)))
  have gt := room.scan.wide
  let joiner := wrap (t := t) gt (nonzeroTerm (.var (n := 3) 2))
    (.eq (TreeScan.ctx (.var 2)) (TreeScan.push (.var 1) .zero)) (loaded p q r (.var 2))
  let intro := (joiner.run good (directValid valid) (fromEnv ctx)).history L
  let rule := ((prove room p q r (.var 0) (.var 1) (.var 2)).run good
    (directValid valid) (fromEnv ctx)).history L
  let first := readAt (L := L) ok gt good a b mark ctx v q
  let lit := alive ctx (TreeScan.Library.lowerLive (Evaluation.raw B))
  let nz := lit.cast (pairMove 3 (pairMove 1 (.refl (Positive.literal B))
    (zeroMove (t := t) gt τ (Evaluation.lower B))) (.refl _))

  let eq := rootContext (U := U) ctx shape
  let eq' := eq.cast (t.staticForm (direct τ)
    (.eq (TreeScan.ctx (.var 2)) (TreeScan.push (.var 1) .zero)) small)
  let last := load gt good b table ctx v (Evaluation.raw A) p q
  let facts := ((intro.apply (nz.history L)).apply (eq'.history L)).apply (last.history L)
  exact (rule.apply first).apply facts

end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
