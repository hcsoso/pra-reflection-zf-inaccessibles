import TimeTravelZF.CertificateSessionMinimumSeedScannerSymbols
import TimeTravelZF.CertificateScanTableCodes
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

open TreeScan.Travel.Agreement
open ScanTable.Bridge (GateFits checkWord)
open Slot (compiled formulaPeak)
variable {S : Slot 2} {Γ : List (Formula 2)}
structure Room (S : Slot 2) : Prop where
  gate : GateFits S
  width : formulaPeak (WidthScan.valid (.var (n := 29) 12) .zero) < S.arity

def capacity : Capacity Room := by derive_capacity

def reads (scan x g : Term 2) :=
  equals (appCode (.numeral 2) (checkWord scan) (cons x (cons g .zero)))
    (Pattern.expr (fun j : Fin 0 => Fin.elim0 j) (.one (n := 0)))

def readEq (r : GateFits S) {s : Term 2} {p : Program 3}
    (σ : Slots 2 29) (h : compiled S Γ s p) :
    Proof Γ (.eq (reads s (σ 0 12) (σ 0 14))
      (S.form σ (TreeScan.provesAt p (.var 12) (.var 14)))) := by
  have e := ScanTable.Bridge.checkCode r h
  have a := S.staticTerm (Δ := Γ) (σ 0) .one
    (Nat.lt_of_lt_of_le (by change 0 < 4; decide : Slot.termPeak (.one (n := 29)) < 4) r.wide)
  exact Template.pairMove 1 (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _)))) a


open Slot.Launch (Symbols)
open Template (HistoryRow)
variable (z : Fields) (k : Nat) (P : Slot.Ports) (rest fallback : Program 3) (T : Symbols)

def transcript (a : Term 2) :=
  let σ := z.physicalSlots k
  Assembly.conj (reads a (σ 0 12) (σ 0 14))
    (Pattern.form σ (WidthScan.valid (.var 12) .zero))

def entry (room : Room (z.seedFrame k P T)) {a : Term 2}
    (eq : Proof hypotheses (.eq a (RootCode.guardThree T.scan)))
    (h : HistoryRow (language k) hypotheses width (((z.seedFields k P T).launching k).tail 0)
      (transcript z k a)) :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    HistoryRow (language k) hypotheses width (((z.seedFields k P T).launching k).tail 0)
      ((z.seedFrame k P T).form (z.physicalSlots k) (Transfer.checked D.scanner .zero (.var 12) (.var 14))) := by
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let S := z.seedFrame k P T
  have e : compiled S hypotheses a D.scanner := eq.eqTrans (z.channelCode k P T.scan).symmEq
  have rd := readEq room.gate (z.physicalSlots k) e
  have wd := S.staticForm (Δ := hypotheses) (z.physicalSlots k) _ room.width
  exact h.cast (Template.pairMove 2 rd wd)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
