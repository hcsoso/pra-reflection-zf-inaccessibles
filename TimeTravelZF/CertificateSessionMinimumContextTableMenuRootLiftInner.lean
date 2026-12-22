import TimeTravelZF.CertificateSessionMinimumContextTableMenuRootLift

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Transfer


open TreeScan.Travel.Inputs.Test (termEq)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)

namespace TowerLift
open Safe
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open ScanTable
open Template (Row)
open SeedSymbols
open TreeScan
open Slot (compiled)
open Script.Scan (nonzeroTerm)
open Dynamic.Session.PhysicalLaunch.NumberSite.DynamicSite.Callback.MountedMenu
variable {Γ : List (Formula 2)} {W G X Y Z A B U : Term 2}
variable (E : Engines) (k : Nat)
set_option maxHeartbeats 135000
attribute [local irreducible] Arithmetic.Certificate.program

variable {S : Slot 2} {σ : Slots 2 m} {d : Nat}
open LaunchCode (scannerAt choices leaf inner outer)

def required (k : Nat) := Slot.peak (TreeScan.scan (Root.old k)) + 1

def priorEq (cap : required k ≤ S.arity) (gt : 3 < S.arity)
    (σ : Slots 2 m) (z : Term m) (small : Slot.termPeak z < S.arity) :
    Proof Γ (.eq (before k (Pattern.expr (σ 0) z))
      (S.form σ (accepted (Root.old k) z))) := by
  have h : S.compiled Γ (ScannerCode.fixedP (TreeScan.scan (Root.old k))) (TreeScan.scan (Root.old k)) :=
    .fixed _ cap
  have a := Slot.compiled.application (σ := σ 0) (v := fun _ : Fin 1 => z)
    h (fun _ => S.staticTerm (σ 0) z small)
  have b := S.staticTerm (Δ := Γ) (σ 0) .one (Nat.lt_of_lt_of_le
    (by change 0 < 4; decide : Slot.termPeak (.one (n := m)) < 4) gt)
  exact Template.pairMove 1 a b

def chosenEq {q : Program 3} (cap : Bridge.Fits S) (h : S.compiled Γ U q)
    (σ : Slots 2 m) (z : Term m) (small : Slot.termPeak z < S.arity) :
    Proof Γ (.eq (chosen U (Pattern.expr (σ 0) z)) (S.form σ (accepted q z))) := by
  have a := Slot.compiled.application (σ := σ 0) (v := fun _ : Fin 1 => z)
    (Bridge.scanCode cap h) (fun _ => S.staticTerm (σ 0) z small)
  have b := S.staticTerm (Δ := Γ) (σ 0) .one (Nat.lt_of_lt_of_le
    (by change 0 < 4; decide : Slot.termPeak (.one (n := m)) < 4) cap.wide)
  exact Template.pairMove 1 a b

def acceptedOk (ok : S.Good Γ) (v : Admissible Γ σ W) (q : Program 3) (z : Term m) :
    Proof Γ (well W (S.form σ (accepted q z))) :=
  equalsOk (S.exprOk ok (σ 0) (v.valid 0) (.unary (TreeScan.scan q) z))
    (S.exprOk ok (σ 0) (v.valid 0) .one)

def viaInner (N e : Term 2) (ctx : Proof Γ (envOk W G))
    (ok : S.Good Γ) (v : Admissible Γ σ W)
    (space : LaunchCode.Plain S) (cap : required k ≤ S.arity)
    {p q : Program 3} (ha : Proof Γ (symbolOk (.numeral 3) A))
    (a : S.compiled Γ A p) (b : S.compiled Γ (E.value (Specialize.extra k) N N e) q)
    (z : Term m) (small : Slot.termPeak z < S.arity) :
    Row Γ W G (S.form σ (.imp (accepted (Root.old k) z)
      (accepted (Reader.scanner (inner p q)) z))) := by
  let X := Pattern.expr (σ 0) z
  have hx := Pattern.exprProof (σ 0) (v.valid 0) z
  let start := before k X
  have h := beforeOk k hx
  have old : Row Γ W (cons start G) start := ⟨_,Assembly.premise ctx h⟩
  let inn := toInner E k N e (extendEnv h ctx) ha hx old
  let word := LaunchCode.scanner space (LaunchCode.either space a b)
  let target := Reader.scanner (inner p q)
  have accept := inn.cast (chosenEq space.scan word σ z small)
  let r : Row Γ W G (arrow start (S.form σ (accepted target z))) :=
    ⟨_,introArithmetic ctx h (acceptedOk ok v target z) accept.check⟩
  exact r.cast (Template.pairMove 3 (priorEq k cap space.scan.wide σ z small) (.refl _))

end TowerLift
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
