import TimeTravelZF.CertificateSessionMinimumSeedScannerMerged
import TimeTravelZF.CertificateSessionMinimumSeedScannerOldRead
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
set_option maxHeartbeats 160000

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open TreeScan (provesAt cutCell push deniedCtx cutRule)
open Script.Scan (nonzeroTerm liveEq)
open ScanTable
open Template (Row)
open Dynamic.Session.UnaryRead (evaluate)
namespace Initial
variable {S : Slot 2} {q : Program 3} {a b g l t x : Term n}

open TreeScan.Travel.Agreement
open Transfer
open RootCut (four)
variable {Γ : List (Formula 2)} {W G A B C D P T Z L R X : Term 2}

def moveRule {s : Slot 2} (gt : 3 < s.arity) (p : Program 3) :
    Procedure s (m := 4) [] (.imp (.eq (.var 0) (.var 1)) (.imp (.eq (.var 2) (.var 3))
      (.imp (provesAt p (.var 1) (.var 3)) (provesAt p (.var 0) (.var 2))))) :=
  .impIntro (.impIntro (.impIntro (.chainEq gt (.binary gt (TreeScan.checkAt p)
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))))
    (.logical (.premise .zero)))))

def moveRead (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (symbolOk (.numeral 3) X))
    (a : Proof Γ (expression W A)) (b : Proof Γ (expression W B))
    (c : Proof Γ (expression W C)) (d : Proof Γ (expression W D))
    (e : Row Γ W G (equals A B)) (f : Row Γ W G (equals C D))
    (h : Row Γ W G (reads X B D)) : Row Γ W G (reads X A C) := by
  let σ := four A B C D
  have v := directValid (Safe.fourOk a b c d)
  have r := Cut.room X
  have gt := r.gate.wide
  have var (i : Fin 4) : Slot.termPeak (.var i) < (Cut.slot X).arity :=
    Nat.lt_trans (by change 0 < 3; decide) gt
  have s := (moveRule gt Cut.marker).run (fun _ => hx) v (ClaimCode.Path.fromEnv ctx)
  have l := Cut.readForm r (Cut.compiled (Γ := Γ) X) σ (var 1) (var 3)
  have y := Cut.readForm r (Cut.compiled (Γ := Γ) X) σ (var 0) (var 2)
  have z := Template.Row.cast s (Template.pairMove 3 (.refl (equals A B))
    (Template.pairMove 3 (.refl (equals C D)) (Template.pairMove 3 l y))).symmEq
  have out := Cut.validRead hx a c
  have need := arrowOk (Cut.validRead hx b d) out
  exact ⟨_,applyRow ctx out (applyRow ctx need
    (applyRow ctx (arrowOk (equalsOk c d) need) z.check e.check) f.check) h.check⟩

def moveWidthLaw : Proof (n := 2) [] (.imp (.eq (.var 0) (.var 1))
    (.imp (WidthScan.valid (.var 1) .zero) (WidthScan.valid (.var 0) .zero))) :=
  .impIntro (.impIntro (WidthScan.change
    (Proof.symmEq (.logical (.premise (.succ .zero)))) (.refl _) (.logical (.premise .zero))))

def widthOk (a : Proof Γ (expression W A)) : Proof Γ (well W (widthCode A)) :=
  Pattern.formProof (directValid (xs := fun _ : Fin 1 => A) (fun _ => a)).valid _

def moveWidth (ctx : Proof Γ (envOk W G)) (a : Proof Γ (expression W A)) (b : Proof Γ (expression W B))
    (e : Row Γ W G (equals A B)) (h : Row Γ W G (widthCode B)) : Row Γ W G (widthCode A) := by
  let v := directValid (xs := Scan.slots A B) (Fin.cases a (Fin.cases b (fun i => Fin.elim0 i)))
  have r := Template.Standard.applyFixed v (ClaimCode.Path.fromEnv ctx) moveWidthLaw
  exact ⟨_,applyRow ctx (widthOk a) (applyRow ctx (arrowOk (widthOk b) (widthOk a))
    r.check e.check) h.check⟩
end Initial
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
