import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainTrigger
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterApply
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
set_option maxHeartbeats 130000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Volumes
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G X Y Z A B C U V : Term 2}
set_option pp.maxSteps 120

open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (Ready)
open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (applyZero)
open SourceProgram.Checked (run runOk)
open RootCut (four)
open Safe (probe probeOk)
open Links (added denied cutRead)
open Carry (read wide number)


def auxLive (ctx : Proof Γ (envOk W G)) (ha : Proof Γ (expression W A))
    (hc : Proof Γ (expression W C)) (hb : Proof Γ (expression W B)) :
    Row Γ W G (Safe.live (aux A C B)) := by
  let v := args3 A C B
  let t := cell (.var (n := 3) 0) (.var 1) (.var 2)
  have ok : ∀ j, Proof Γ (expression W (v j)) :=
    Fin.cases ha (Fin.cases hc (Fin.cases hb (fun i => Fin.elim0 i)))
  have h : Proof [] (nonzeroTerm t) := liveEq (nodeEq _ _).symmEq (.succNotZero _)
  exact Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) h

def auxCtx (ctx : Proof Γ (envOk W G)) (ha : Proof Γ (expression W A))
    (hc : Proof Γ (expression W C)) (hb : Proof Γ (expression W B)) :
    Row Γ W G (Safe.context (aux A C B) (added A C)) := by
  let v := args3 A C B
  let t := cell (.var (n := 3) 0) (.var 1) (.var 2)
  have ok : ∀ j, Proof Γ (expression W (v j)) :=
    Fin.cases ha (Fin.cases hc (Fin.cases hb (fun i => Fin.elim0 i)))
  have h : Proof [] (.eq (TreeScan.ctx t) (push (.var 0) (.var 1))) := cellContext _ _ _ _ _
  exact Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) h

def moveRun (e : Proof Γ (.eq U V)) : Proof Γ (.eq (run U) (run V)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _)))

def closedHit (hu : Proof Γ (symbolOk (.numeral 2) U)) (hv : Proof Γ (symbolOk (.numeral 2) V))
    (hc : Proof Γ (expression W C)) (ctx : Proof Γ (envOk W G))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z)) :
    Row Γ W G (hit (ScannerCode.closed (guardedBinary U) (guardedBinary V)) (aux (run U) C (run V)) Y Z) := by
  have eu : Proof Γ (.eq (guardedBinary U) U) := RootCode.yes _ _ hu
  have ev : Proof Γ (.eq (guardedBinary V) V) := RootCode.yes _ _ hv
  have h := closedGate (checkedBinary U) (checkedBinary V) hc ctx hy hz
  have eq : Proof Γ (.eq (aux (run (guardedBinary U)) C (run (guardedBinary V))) (aux (run U) C (run V))) :=
    Carry.exprMove (v := args3 (run (guardedBinary U)) C (run (guardedBinary V))) (z := args3 (run U) C (run V))
      (Fin.cases (moveRun eu) (Fin.cases (.refl C) (Fin.cases (moveRun ev) (fun j => Fin.elim0 j))))
      (cell (.var 0) (.var 1) (.var 2))
  exact h.cast (Safe.Bundle.mapHit (.refl _) eq (.refl _) (.refl _))

def readCell (E : Engines) (k : Nat) (u : Term 2)
    (hu : Proof Γ (symbolOk (.numeral 2) u)) (hc : Proof Γ (expression W C))
    (ctx : Proof Γ (envOk W G)) :
    Row Γ W G (Carry.read (E.arm k u) (aux BookCode.book C (run (OpenCode.assemble u))) (added BookCode.book C)) := by
  let x := aux BookCode.book C (run (OpenCode.assemble u))
  have ha := CodeValidity.book (Γ := Γ) W
  have hb := runOk W (CodeValidity.assemble hu)
  have hx := goodAux ha hc hb
  have hg := Sequence.assemble (BookCode.context (.var 0) (.var 1) (.var 2) (.var 3)) ha hc ha hc
  have h := E.innerValid (Γ := Γ) k u
  have l := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.lhs (.var 0)))
  have r := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.rhs (.var 0)))
  let ok := SeedSymbols.closed (checkedBinary (Δ := Γ) (.binary BookCode.bad (.var 0) (.var 1)))
    (checkedBinary (OpenCode.assemble u))
  have tail := E.valid (Δ := Γ) (Transfer.Specialize.extra k) (.var (n := 2) 0) (.var 0) (.var 1)
  let p := closedHit (CodeValidity.badOk (.var 0) (.var 1)) (CodeValidity.assemble hu) hc ctx l r
  let arm := Safe.eitherAt false ctx ok tail hx l r p
  let select := Safe.reader ctx hx l r (E.armValid k u) arm
  exact Safe.enter ctx h hx hg (auxCtx ctx ha hc hb) (Safe.accept ctx h hx (auxLive ctx ha hc hb) select)

end Volumes
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
