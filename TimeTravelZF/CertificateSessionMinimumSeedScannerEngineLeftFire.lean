import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeft
import TimeTravelZF.CertificateSessionMinimumSeedSwitchCallbackLocal

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Engines
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch
open NumberSite
open Template (Row)
open Safe
open Transfer
open TreeScan
open ScanTable.FixedLookup.NumberGate (fires)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open Script.Scan (nodeLive nonzeroTerm liveEq)
open ClaimCode.Path.ArithmeticRead (direct directValid)
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option pp.maxSteps 120

variable {n : Nat} {S : Slot 2} {Γ : List (Formula 2)} {w g i a : Term 2}
variable {s t : DynamicSite} {q : Program 3}

def liveLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (.binary .nodeCode (.var 1) (.var 2)))
    (nonzeroTerm (.var 0))) :=
  .impIntro (liveEq (Proof.symmEq (.logical (.premise .zero))) (nodeLive _ _))

def alive {Δ : List (Formula n)} {x y z : Term n} (gt : 3 < S.arity)
    (p : Procedure S Δ (.eq x (.binary .nodeCode y z))) : Procedure S Δ (nonzeroTerm x) := by
  have l := Procedure.fixed (Γ := Δ) (slot := S) (args3 x y z) liveLaw
    (Nat.lt_of_lt_of_le (by decide) gt)
  simp only [nonzeroTerm,Formula.neg,Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst] at l
  exact l.impElim p

/-- A firing request fixes the node's context. The opcode-9 detector
    ignores the two recursive answers, so it also fires on the actual probes. -/
def fromFire {Δ : List (Formula n)} {u : Term n} (gt : 3 < S.arity) (b c : Term n)
    (p : Procedure S Δ (fires (Switch.key q t.test) u)) :
    Procedure S Δ (.conj (nonzeroTerm (Read.subject u))
      (.conj (.eq (TreeScan.ctx (Read.subject u)) (Read.context u))
        (.eq (.ternary t.test (Read.subject u) b c) .one))) := by
  have h := (Switch.detect gt q t.test u).conjRight.impElim p
  have shape := (t.detect gt q u).impElim p
  have test := Procedure.chainEq gt (.symm gt (.small gt (t.witness _ _ _))) h.conjRight
  exact join gt (alive gt shape.conjLeft)
    (join gt h.conjLeft (.chainEq gt (.small gt (t.witness _ b c)) test))

def nodeAt (S : Slot 2) (a : Term 2) :=
  S.expr (fun _ : Fin 1 => a) (Read.subject (.var 0))

def contextAt (S : Slot 2) (a : Term 2) :=
  S.expr (fun _ : Fin 1 => a) (Read.context (.var 0))

def firedAt (S : Slot 2) (t : DynamicSite) (q : Program 3) (a : Term 2) :=
  S.form (direct (fun _ : Fin 1 => a)) (fires (Switch.key q t.test) (.var 0))

open DynamicSite (Bound wide)
def readFire (k : Nat) (u : Term 2) (env : Proof Γ (envOk w g))
    (ok : S.Good Γ) (ha : Proof Γ (expression w a))
    (lt : Proof Γ (Internal.lower (.var 0) (.unary .succ i)))
    (space : DynamicSite.price.width ≤ S.arity) (channels : Bound S Γ s t (.var 0) (.var 1) i)
    (fire : Row Γ w g (firedAt S t q a)) :
    Row Γ w g (reads ((s.engines wide).inner k u) (nodeAt S a) (contextAt S a)) := by
  let Q := (s.engines wide).inner k u
  let x := nodeAt S a
  let y := contextAt S a
  have gt := Nat.lt_of_lt_of_le wide space
  have hx : Proof Γ (expression w x) := S.exprOk ok (fun _ : Fin 1 => a)
    (fun _ => ha) (Read.subject (.var 0))
  have hy : Proof Γ (expression w y) := S.exprOk ok (fun _ : Fin 1 => a)
    (fun _ => ha) (Read.context (.var 0))
  have h := (s.engines wide).innerValid (Γ := Γ) k u
  have l := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.lhs (.var 0)))
  have r := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.rhs (.var 0)))
  let σ := args3 a (probe Q (Safe.left x)) (probe Q (Safe.right x))
  let v := directValid (xs := σ) (Fin.cases ha (Fin.cases l (Fin.cases r (fun j => Fin.elim0 j))))
  let P := fires (Switch.key q t.test) (.var (n := 3) 0)
  let G := ClaimCode.Path.fromEnv env
  have premise : Procedure S [P] P := .logical (.premise .zero)
  let law := fromFire (u := .var 0) (q := q) (t := t) gt (.var 1) (.var 2) premise
  let z := (Procedure.impIntro law.conjLeft).run ok v G
  let c := (Procedure.impIntro law.conjRight.conjLeft).run ok v G
  let f := (Procedure.impIntro law.conjRight.conjRight).run ok v G
  have ex : Row Γ w g (S.form (direct σ) P) := fire
  have nz := Template.mp (S := S.scope ok) (e := (show S.language.E 3 from direct σ))
    (show (S.scope ok).Valid (m := 3) (direct σ) w from v) G z ex
  have eq := Template.mp (S := S.scope ok) (e := (show S.language.E 3 from direct σ))
    (show (S.scope ok).Valid (m := 3) (direct σ) w from v) G c ex
  have fired := Template.mp (S := S.scope ok) (e := (show S.language.E 3 from direct σ))
    (show (S.scope ok).Valid (m := 3) (direct σ) w from v) G f ex
  have n₀ := S.staticForm (Δ := Γ) (direct (fun _ : Fin 1 => x)) (nonzeroTerm (.var 0))
    (Nat.lt_of_lt_of_le (by decide) gt)
  have c₀ := S.staticForm (Δ := Γ) (direct (Scan.slots x y)) (.eq (TreeScan.ctx (.var 0)) (.var 1))
    (Nat.lt_of_lt_of_le (by decide) gt)
  exact dynamicRead k u env hx hy (nz.cast n₀.symmEq) (eq.cast c₀.symmEq) lt space channels fired

open DynamicSite.Callback (production outerBound)

/-- Specialize to the actual generated scanner. The bound for the proof
    channel is transported through the same outer closure as the callback. -/
def readProduction (k : Nat) (u : Term 2) (env : Proof Γ (envOk w g))
    (ok : S.Good Γ) (ha : Proof Γ (expression w a))
    (lt : Proof Γ (Internal.lower (.var 0) (.unary .succ i)))
    (space : DynamicSite.price.width ≤ S.arity)
    (cost : DynamicSite.Callback.cost.width ≤ S.arity)
    (channels : Bound S Γ s t (.var 0) (.var 1) i)
    (fire : Row Γ w g (firedAt S (Fabric.outer t) q a)) :
    Row Γ w g (reads ((production s).inner k u) (nodeAt S a) (contextAt S a)) :=
  readFire k u env ok ha lt space (outerBound cost channels) fire

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Engines
