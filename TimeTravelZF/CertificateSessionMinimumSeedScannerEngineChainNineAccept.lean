import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainNineFire
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreeBundle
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
set_option maxHeartbeats 450000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Numerics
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

open Dynamic.Session.PhysicalLaunch.NumberSite
open TreeScan.Travel.Agreement
open TreeScan.Travel.Inputs
open Transfer
open Script.Scan (tl hd)
open TreeScan.Travel (mem memTail memHead)
open Links (minus has)
open Fabric.Agree.Rule (applyAt)
open DynamicSite (Bound wide safe)
open DynamicSite.Callback (production localSlot localGood boundAt)
variable {s t : DynamicSite} {i j k : Nat} {d : Term n}
variable {D N I F : Term 2}



variable {w c e f τ l : Term n}

def active (E : Engines) (k : Nat) (z d e : Term n) :=
  PathCode.either 3 z (E.value (Specialize.extra k) d d e)

def safeActive (E : Engines) (k : Nat) (d e : Term n) (h : Proof Δ (symbolOk (.numeral 3) z)) :
    Proof Δ (symbolOk (.numeral 3) (active E k z d e)) :=
  SeedSymbols.either h (E.valid _ _ _ _)

def readAt (E : Engines) (k : Nat) (ctx : Proof Γ (envOk W G))
    (hz : Proof Γ (symbolOk (.numeral 3) Z)) (ha : Proof Γ (expression W A))
    (hb : Proof Γ (expression W B)) (hi : Proof Γ (expression W D)) (hc : Proof Γ (expression W C))
    (lt : Proof Γ (Internal.lower N (.unary .succ I)))
    (rule : ∀ {y z}, Proof Γ (expression W y) → Proof Γ (expression W z) →
      Row Γ W G (hit (E.item N F I) (node A B D C) y z)) :
    Row Γ W G (Carry.read (active E k Z N F) (node A B D C) (added B C)) := by
  let x := node A B D C
  let v := four A B D C
  let t := ChainCode.left (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
  have ok : ∀ j, Proof Γ (expression W (v j)) :=
    Fin.cases ha (Fin.cases hb (Fin.cases hi (Fin.cases hc (fun i => Fin.elim0 i))))
  have nz : Proof [] (nonzeroTerm t) := liveEq (nodeEq _ _).symmEq (.succNotZero _)
  have ce : Proof [] (.eq (TreeScan.ctx t) (push (.var 1) (.var 3))) := cellContext _ _ _ _ _
  let env := ClaimCode.Path.fromEnv ctx
  have live : Row Γ W G (Safe.live x) := Template.Standard.applyFixed (directValid ok) env nz
  have ctxt : Row Γ W G (Safe.context x (added B C)) := Template.Standard.applyFixed (directValid ok) env ce
  have hx := nodeOk ha hb hi hc
  have hg := Sequence.assemble (BookCode.context (.var 0) (.var 1) (.var 2) (.var 3)) hb hc hb hc
  have arm := safeActive E k N F hz
  have h := SeedSymbols.scanner arm
  have l := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.lhs (.var 0)))
  have r := probeOk h (Pattern.exprProof (fun _ : Fin 1 => x) (fun _ => hx) (TreeScan.rhs (.var 0)))
  let m := E.includeItem (Specialize.extra k) ctx hx l r lt (rule l r)
  let p := Safe.eitherAt true ctx hz (E.valid _ _ _ _) hx l r m
  let f := Safe.reader ctx hx l r arm p
  exact Safe.enter ctx h hx hg ctxt (Safe.accept ctx h hx live f)

def size := max capacity.width DynamicSite.price.width

def computed (s : DynamicSite) (N F I : Term n) (p : DynamicSite → Program 3) (x : Term n) :=
  applyAt (safe (p s) N F I) x

def accept (s : DynamicSite) (k : Nat) (ctx : Proof Γ (envOk W G))
    (hz : Proof Γ (symbolOk (.numeral 3) Z)) (ha : Proof Γ (expression W A))
    (hb : Proof Γ (expression W B)) (hi : Proof Γ (expression W D)) (hc : Proof Γ (expression W C))
    (lt : Proof Γ (Internal.lower N (.unary .succ I))) (h : Row Γ W G (negative A C))
    (l : Row Γ W G (equals (computed s N F I DynamicSite.principal (node A B D C)) A))
    (r : Row Γ W G (equals (computed s N F I DynamicSite.subject (node A B D C)) B)) :
    Row Γ W G (Carry.read (active (s.engines DynamicSite.wide) k Z N F) (node A B D C) (added B C)) := by
  refine readAt (s.engines DynamicSite.wide) k ctx hz ha hb hi hc lt ?_
  intro y z hy hz'
  let T := localSlot s size N F I Z
  have room : Room T := capacity.fits T (Nat.le_max_left _ _)
  have ok := localGood s size N F I hz
  have b := boundAt (Γ := Γ) s room.gt N F I Z
  have hx := nodeOk ha hb hi hc
  let v := packet (node A B D C) y z A B D C
  have a : ∀ j, Proof Γ (expression W (v j)) := Fin.cases hx (Fin.cases hy (Fin.cases hz'
    (Fin.cases ha (Fin.cases hb (Fin.cases hi (Fin.cases hc (fun u => Fin.elim0 u)))))))
  exact fire (X := node A B D C) (A := A) (B := B) (D := D) (C := C) room ok (DynamicSite.model room.gt)
    b.principal b.subject (b.trigger (Nat.le_max_right _ _))
    (directValid a) ctx ⟨_,reflRow ctx hx⟩ l r h

end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
