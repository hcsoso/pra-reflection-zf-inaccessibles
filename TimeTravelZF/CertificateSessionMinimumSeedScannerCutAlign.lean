import TimeTravelZF.CertificateSessionMinimumSeedScannerCutReader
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
namespace Cut
variable {S : Slot 2} {q : Program 3} {a b g l t x : Term n}

open ScannerCode (fixedP)
open Transfer Aux Aux.Replay
open RootCut (four)
open Safe (hit)
variable {Γ : List (Formula 2)} {W G A B C D X Y : Term 2}

open Template (pairMove)
def readForm (r : Fits S) (v : S.compiled Γ X q)
    (σ : Fin 4 → Term 2) {x y : Term 4} (s : Slot.termPeak x < S.arity) (t : Slot.termPeak y < S.arity) :
    Proof Γ (.eq (reads X (Pattern.expr σ x) (Pattern.expr σ y)) (S.form (direct σ) (provesAt q x y))) := by
  let τ := direct σ
  have h := Bridge.checkCode r.gate v
  have a := S.staticTerm (Δ := Γ) σ .one
    (Nat.lt_of_lt_of_le (by change 0 < 4; decide : Slot.termPeak (.one (n := 4)) < 4) r.gate.wide)
  exact pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode h (mapTwo .nodeCode (S.staticTerm σ _ s)
      (mapTwo .nodeCode (S.staticTerm σ _ t) (.refl _)))))) a

def hitForm (r : Fits S) (v : S.compiled Γ X q) (σ : Fin 4 → Term 2) :
    Proof Γ (.eq (hit X (Pattern.expr σ staticCell) unitCode unitCode) (S.form (direct σ) (pass q))) := by
  have a := S.staticTerm (Δ := Γ) σ .one
    (Nat.lt_of_lt_of_le (by change 0 < 4; decide : Slot.termPeak (.one (n := 4)) < 4) r.gate.wide)
  exact pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode v (mapTwo .nodeCode (S.staticTerm σ _ r.term)
      (mapTwo .nodeCode a (mapTwo .nodeCode a (.refl _))))))) a

def statement (X : Term 2) (σ : Fin 4 → Term 2) :=
  let obj := Pattern.expr σ staticCell
  arrow (reads X (σ 2) (Pattern.expr σ leftCtx))
    (arrow (reads X (σ 3) (Pattern.expr σ rightCtx))
      (arrow (arrow (hit (fixedP cutRule) obj unitCode unitCode) (hit X obj unitCode unitCode))
        (reads X obj (σ 1))))

def align (r : Fits S) (v : S.compiled Γ X q) (σ : Fin 4 → Term 2) :
    Proof Γ (.eq (statement X σ) (S.form (direct σ) (law q))) := by
  have var (i : Fin 4) : Slot.termPeak (.var i) < S.arity :=
    Nat.lt_trans (by change 0 < 3; decide) r.gate.wide
  have l := readForm r v σ (var 2) r.left
  have y := readForm r v σ (var 3) r.right
  have c := readForm r v σ r.term (var 1)
  have p : S.compiled Γ (fixedP cutRule) cutRule :=
    .fixed _ (Nat.lt_of_lt_of_le (by decide : Slot.peak cutRule < 4) r.gate.wide)
  exact pairMove 3 l (pairMove 3 y (pairMove 3 (pairMove 3 (hitForm r p σ) (hitForm r v σ)) c))

def proof (ctx : Proof Γ (envOk W G)) (hx : Proof Γ (symbolOk (.numeral 3) X))
    {σ : Fin 4 → Term 2} (ok : ∀ i, Proof Γ (expression W (σ i))) :
    Row Γ W G (statement X σ) := by
  have good : (slot X).Good Γ := fun _ => hx
  let r := (derive (room X) marker).run good (directValid ok) (ClaimCode.Path.fromEnv ctx)
  exact Template.Row.cast r (align (room X) (compiled X) σ).symmEq
end Cut
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
