import TimeTravelZF.CertificateSessionMinimumSeedScannerPromote

import TimeTravelZF.CertificateSessionMinimumSeedScannerSafe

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
namespace Safe

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open ScanTable
open Template (Ambient Row)


open TreeScan.Travel (pair fst snd)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (leftField rightField)


open ScannerCode (includeBooks basics literals fixedP)
open Aux Aux.Replay
variable {w g x a b c : Term n}


open ScanTable.FixedLookup
open SeedSymbols
open TreeScan
open Slot (compiled)
variable {Γ : List (Formula 2)} {W G X Y : Term 2}

open Script.Scan (nonzeroTerm)
open Template (pairMove)
open ClaimCode.Path.ArithmeticRead (direct)
variable {y : Term n} {U : Term 2}

def probe (q t : Term n) := appCode .one (ScannerCode.scan q) (cons t .zero)
def chosen (q t : Term n) := equals (probe q t) (Bundle.one n)
def left (t : Term n) := Pattern.expr (fun _ : Fin 1 => t) (TreeScan.lhs (.var 0))
def right (t : Term n) := Pattern.expr (fun _ : Fin 1 => t) (TreeScan.rhs (.var 0))
def live (t : Term n) := Pattern.form (direct (fun _ : Fin 1 => t)) (nonzeroTerm (.var 0))
def context (t y : Term n) := Pattern.form (direct (Scan.slots t y)) (.eq (TreeScan.ctx (.var 0)) (.var 1))
def fired (q t : Term n) := hit q t (probe q (left t)) (probe q (right t))

def probeOk (u : Proof Δ (symbolOk (.numeral 3) x)) (a : Proof Δ (expression w y)) :
    Proof Δ (expression w (probe x y)) :=
  applicationOk (SeedSymbols.scan u) (consArgs a (nilArgs w))

def chosenOk {u : Term n} (hu : Proof Δ (symbolOk (.numeral 3) u)) (a : Proof Δ (expression w x)) :
    Proof Δ (well w (chosen u x)) :=
  equalsOk (probeOk hu a) (Pattern.exprProof (fun j : Fin 0 => Fin.elim0 j) (fun j => Fin.elim0 j) .one)

structure EntryRoom (S : Slot 2) : Prop where
  scan : Space S
  check : Bridge.GateFits S
  node : Bridge.NodeFits S (.var (n := 1) 0) (.var 0)
  nonzero : Slot.formulaPeak (nonzeroTerm (.var (n := 1) 0)) < S.arity
  ctx : Slot.formulaPeak (Formula.eq (TreeScan.ctx (.var (n := 2) 0)) (.var 1)) < S.arity

def entrySpace : Capacity EntryRoom := by derive_capacity

def entrySlot (u : Term 2) : Slot 2 := ⟨entrySpace.width,fun _ => u,fun _ => .zero⟩

def acceptedEq {S : Slot 2} {q : Program 3} (r : EntryRoom S) (h : S.compiled Γ U q)
    (σ : Fin m → Term 2) (i : Fin m) :
    Proof Γ (.eq (chosen U (σ i)) (S.form (direct σ) (TreeScan.accepted q (.var i)))) := by
  have a := Slot.compiled.application (σ := σ) (v := fun _ : Fin 1 => Term.var i)
    (Bridge.scanCode r.check.toFits h) (fun _ => .refl _)
  have b := S.staticTerm (Δ := Γ) σ .one (Nat.lt_of_lt_of_le
    (by change 0 < 4; decide : Slot.termPeak (.one (n := m)) < 4) r.scan.wide)
  exact pairMove 1 a b

def firedEq {S : Slot 2} {q : Program 3} (r : EntryRoom S) (h : S.compiled Γ U q) (t : Term 2) :
    let σ := fun _ : Fin 1 => t
    Proof Γ (.eq (fired U t) (S.form (direct σ) (.eq (TreeScan.localRule q (.var 0)) .one))) := by
  let σ := fun _ : Fin 1 => t
  let x := Term.var (n := 1) 0
  have eq := Bridge.scanCode r.check.toFits h
  have b := S.staticTerm (Δ := Γ) σ .one (Nat.lt_of_lt_of_le
    (by decide : Slot.termPeak (.one (n := 1)) < 4) r.scan.wide)
  have l := Slot.compiled.application (σ := σ) (v := fun _ : Fin 1 => TreeScan.lhs x)
    eq (fun _ => S.staticTerm σ _ r.node.leftTerm)
  have y := Slot.compiled.application (σ := σ) (v := fun _ : Fin 1 => TreeScan.rhs x)
    eq (fun _ => S.staticTerm σ _ r.node.rightTerm)
  exact pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode h (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode l
      (mapTwo .nodeCode y (.refl _))))))) b

def acceptRule {S : Slot 2} (r : EntryRoom S) (q : Program 3) :
    let x := Term.var (n := 1) 0
    Procedure S [] (.imp (nonzeroTerm x) (.imp (.eq (TreeScan.localRule q x) .one)
      (TreeScan.accepted q x))) :=
  .impIntro (.impIntro (.chainEq r.scan.wide
    (openScan r.scan q _ (.logical (.premise (.succ .zero)))) (.logical (.premise .zero))))

def enterRule {S : Slot 2} (r : EntryRoom S) (q : Program 3) :
    let x := Term.var (n := 2) 0
    Procedure S [] (.imp (.eq (TreeScan.ctx x) (.var 1)) (.imp (TreeScan.accepted q x)
      (provesAt q x (.var 1)))) :=
  .impIntro (.impIntro (enterScan r.scan.wide
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def accept (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (hx : Proof Γ (expression W X)) (nz : Row Γ W G (live X)) (hit : Row Γ W G (fired U X)) :
    Row Γ W G (chosen U X) := by
  let S := entrySlot U
  let p := Slot.marker S.arity
  have e : S.compiled Γ U p := by unfold Slot.compiled p; rw [Slot.replaceMarker]; exact .refl _
  have cap : EntryRoom S := entrySpace.fits _ (Nat.le_refl _)
  let σ := fun _ : Fin 1 => X
  let v := directValid (xs := σ) (fun _ => hx)
  let pr := (acceptRule cap p).run (fun _ => u) v (ClaimCode.Path.fromEnv ctx)
  let r := Template.Row.cast pr (pairMove 3 (S.staticForm (direct σ) _ cap.nonzero)
    (pairMove 3 (firedEq cap e X) (acceptedEq cap e σ 0))).symmEq

  have ok := chosenOk u hx
  have l := Pattern.exprProof σ (fun _ => hx) (TreeScan.lhs (.var 0))
  have s := Pattern.exprProof σ (fun _ => hx) (TreeScan.rhs (.var 0))
  have wd := arrowOk (hitOk u hx (probeOk u l) (probeOk u s)) ok
  exact ⟨_,applyRow ctx ok (applyRow ctx wd r.check nz.check) hit.check⟩

def enter (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (hx : Proof Γ (expression W X)) (hy : Proof Γ (expression W Y))
    (same : Row Γ W G (context X Y)) (ok : Row Γ W G (chosen U X)) :
    Row Γ W G (reads U X Y) := by
  let S := entrySlot U
  let p := Slot.marker S.arity
  have e : S.compiled Γ U p := by unfold Slot.compiled p; rw [Slot.replaceMarker]; exact .refl _
  have cap : EntryRoom S := entrySpace.fits _ (Nat.le_refl _)
  let σ := Scan.slots X Y
  let v := directValid (xs := σ) (Fin.cases hx (Fin.cases hy (fun j => Fin.elim0 j)))
  let pr := (enterRule cap p).run (fun _ => u) v (ClaimCode.Path.fromEnv ctx)
  let r := Template.Row.cast pr (pairMove 3 (S.staticForm (direct σ) _ cap.ctx)
    (pairMove 3 (acceptedEq cap e σ 0) (readWord cap.check e X Y))).symmEq
  have sy := SeedSymbols.move (Bridge.checkCode cap.check e) (Slot.valid (p := S) (fun _ => u) (checkAt p))
  have wd := equalsOk (applicationOk sy (consArgs hx (consArgs hy (nilArgs W))))
    (Pattern.exprProof (fun j : Fin 0 => Fin.elim0 j) (fun j => Fin.elim0 j) .one)
  exact ⟨_,applyRow ctx wd (applyRow ctx (arrowOk (chosenOk u hx) wd) r.check same.check) ok.check⟩

end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
