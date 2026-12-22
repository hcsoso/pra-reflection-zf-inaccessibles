import TimeTravelZF.CertificateScanTableDisabled

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan Script.Scan
open Slot (compiled peak termPeak formulaPeak)
open ScannerCode (fixedP)
variable {n m : Nat} {Δ : List (Formula n)} {S T : Slot n}
variable {p q : Program 3} {z : Term n}
set_option maxHeartbeats 500000
set_option pp.maxSteps 310

open Template (pairMove)
open Pattern (Slots)
variable {x g : Term m}

open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Inaccessible.Induction.Transfer
open FixedBook (full outside Requirements)
open Template (HistoryRow Row Ambient)

def source (q : Program 3) (u : Term m) :=
  Formula.conj (Frozen.Registers.disabled q u)
    (TreeScan.enabled q q (Slot.registerNode u) (Slot.registerContext u))

def sourceEq (σ : Slots n m) (u : Term m)
    (s : DirectFits S (Slot.registerNode u) (Slot.registerContext u))
    (t : DirectFits T (Slot.registerNode u) (Slot.registerContext u))
    (e : Proof Δ (.eq (S.code p) (T.code q))) :
    Proof Δ (.eq (S.form σ (source p u)) (T.form σ (source q u))) :=
  sameConj σ (disabledEq σ u s t e) (enabledEq σ s.tests t.tests e e)

def remaining (r b : Program 3) (u : Term m) :=
  let x := Slot.registerNode u
  let g := Slot.registerContext u
  Formula.imp (outside r b x g) (.imp (Dynamic.Session.Prune.others (Reader.scanner r) u)
    (TreeScan.enabled r (Reader.scanner r) x g))

def useSource {s : Slot 2} {Γ : List (Formula m)}
    (req : Requirements s) (r b : Program 3) (u : Term m) :
    Procedure s Γ (.imp (source (full r b) u) (remaining r b u)) := by
  refine .impIntro (.impIntro (.impIntro (FixedBook.reduce req r b u ?_ ?_ ?_ ?_)))
  · exact .conjLeft (.logical (.premise (.succ (.succ .zero))))
  · exact .logical (.premise (.succ .zero))
  · exact .logical (.premise .zero)
  · exact .conjRight (.logical (.premise (.succ (.succ .zero))))

variable {s t : Slot 2} {Ξ : List (Formula 2)} {σ : Slots 2 m} {w : Term 2}
variable {L : HistoryInduction.Language}

def transport (ok : t.Good Ξ) (v : Template.Standard.Admissible Ξ σ w) (G : Ambient Ξ w)
    (req : Requirements t) (r b : Program 3) (u : Term m)
    (hs : DirectFits s (Slot.registerNode u) (Slot.registerContext u))
    (ht : DirectFits t (Slot.registerNode u) (Slot.registerContext u))
    (e : Proof Ξ (.eq (s.code p) (t.code (full r b))))
    (h : HistoryRow L Ξ w (G.tail 0) (s.form σ (source p u))) :
    HistoryRow L Ξ w (G.tail 0) (t.form σ (remaining r b u)) := by
  have a := h.cast (sourceEq σ u hs ht e)
  have row := (useSource (Γ := []) req r b u).run ok v G
  exact HistoryRow.apply (Row.history row L) a

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.Bridge
