import TimeTravelZF.CertificateSessionMinimumContextTableMenuRootFinish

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

def before (k : Nat) (X : Term 2) :=
  Pattern.form (direct (fun _ : Fin 1 => X)) (TreeScan.accepted (Root.old k) (.var 0))

def beforeOk (hx : Proof Γ (expression W X)) : Proof Γ (well W (before k X)) :=
  Pattern.formProof (directValid (xs := fun _ : Fin 1 => X) (fun _ => hx)).valid _

def liveAt (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (h : Row Γ W G (before k X)) : Row Γ W G (Safe.live X) := by
  let x := Term.var (n := 1) 0
  have p : Proof [] (.imp (TreeScan.accepted (Root.old k) x) (nonzeroTerm x)) :=
    .impIntro (TreeScan.liveOf (.logical (.premise .zero)))
  have ok := directValid (xs := fun _ : Fin 1 => X) (fun _ => hx)
  let r := Template.Standard.applyFixed ok (ClaimCode.Path.fromEnv ctx) p
  exact ⟨_,applyRow ctx (Pattern.formProof ok.valid (nonzeroTerm x)) r.check h.check⟩

def extraAt (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (expression W X))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z))
    (h : Row Γ W G (before k X)) :
    Row Γ W G (hit (.numeral (program (Specialize.extra k))) X Y Z) := by
  let x := Term.var (n := 3) 0
  let p := Formula.eq (.ternary (Specialize.extra k) x (.var 1) (.var 2)) .one
  have pf : Proof [] (.imp (TreeScan.accepted (Root.old k) x) p) :=
    .impIntro (Includes.apply (.second .here)
      ((Inaccessible.Theory.Compile.TowerReplay.reuseEq _ _ _ _).eqTrans (.logical (.premise .zero))))
  have ok := directValid (xs := args3 X Y Z)
    (Fin.cases hx (Fin.cases hy (Fin.cases hz (fun j => Fin.elim0 j))))
  let r := Template.Standard.applyFixed ok (ClaimCode.Path.fromEnv ctx) pf
  exact ⟨_,applyRow ctx (Pattern.formProof ok.valid p) r.check h.check⟩

def toInner (N e : Term 2) (ctx : Proof Γ (envOk W G))
    (ha : Proof Γ (symbolOk (.numeral 3) A)) (hx : Proof Γ (expression W X))
    (h : Row Γ W G (before k X)) :
    let M := E.value (Specialize.extra k) N N e
    Row Γ W G (chosen (ScannerCode.scanner (PathCode.either 3 A M)) X) := by
  have m := E.valid (Δ := Γ) (Specialize.extra k) N N e
  have pair := SeedSymbols.either ha m
  have symbol := SeedSymbols.scanner pair
  have l := probeOk symbol (Pattern.exprProof (fun _ : Fin 1 => X) (fun _ => hx) (TreeScan.lhs (.var 0)))
  have r := probeOk symbol (Pattern.exprProof (fun _ : Fin 1 => X) (fun _ => hx) (TreeScan.rhs (.var 0)))
  let base := extraAt k ctx hx l r h
  let full := Engines.Lift.bottom E (Specialize.extra k) N e ctx hx l r base
  exact accept ctx symbol hx (liveAt k ctx hx h)
    (Safe.reader ctx hx l r pair (Bundle.liftRight ctx ha m hx l r full))

end TowerLift
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
