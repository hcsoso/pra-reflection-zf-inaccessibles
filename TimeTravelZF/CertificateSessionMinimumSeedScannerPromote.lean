import TimeTravelZF.CertificateSessionMinimumSeedScannerReader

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

structure Promotion (S : Slot 2) : Prop where
  plain : LaunchCode.Plain S
  scan : Space S
  check : Bridge.GateFits S

def promoteSpace : Capacity Promotion := by derive_capacity

def liftOld {S : Slot 2} (space : Space S) (p q : Program 3) :
    Transfers S p (overlay p q) := by
  intro m Ξ t
  let B := TreeScan.accepted p t
  have src : Procedure S (B :: Ξ) B := .logical (.premise .zero)
  have gt := space.wide
  have nz := positive gt src
  exact .impIntro (.chainEq gt (openScan space (overlay p q) t nz)
    (includeChoice gt (.first .here) (.chainEq gt (.small gt (legacyRow p (overlay p q) t)) src)))

def promoteRule {S : Slot 2} (space : Space S) (p q : Program 3) :
    Procedure S (m := 2) [] (.imp (provesAt (Reader.scanner p) (.var 0) (.var 1))
      (provesAt (FixedBook.full p q) (.var 0) (.var 1))) :=
  .impIntro (moveCheck space (liftOld space (FixedBook.middle p) q)
    (moveCheck space (liftOld space (Reader.scanner p) FixedBook.listRule) (.logical (.premise .zero))))

def readWord {S : Slot 2} {p : Program 3} {u : Term 2} (cap : Bridge.GateFits S)
    (h : S.compiled Γ u p) (x y : Term 2) :
    Proof Γ (.eq (reads u x y) (S.form (ClaimCode.Path.ArithmeticRead.direct (Scan.slots x y))
      (provesAt p (.var 0) (.var 1)))) := by
  have l := Slot.compiled.application (σ := Scan.slots x y) (v := Term.var)
    (Bridge.checkCode cap h) (fun _ => .refl _)
  have r := S.staticTerm (Δ := Γ) (Scan.slots x y) .one (Nat.lt_of_lt_of_le
    (by decide : Slot.termPeak (.one (n := 2)) < 4) cap.wide)
  exact Template.pairMove 1 l r

def promote (k : Nat) (u : Term 2) (ctx : Proof Γ (envOk W G))
    (hx : Proof Γ (expression W X)) (hy : Proof Γ (expression W Y))
    (h : Row Γ W G (reads (ScannerCode.scanner (arm k u)) X Y)) :
    Row Γ W G (reads (guardedScan k u) X Y) := by
  let S : Slot 2 := ⟨promoteSpace.width, fun | 0 => arm k u | _+1 => PathCode.table (address u), fun _ => .zero⟩
  have ok : S.Good Γ := by
    intro j
    cases j with
    | zero =>
      exact SeedSymbols.either (SeedSymbols.closed (checkedBinary _) (checkedBinary _))
        (valid (Specialize.extra k) _ _ _)
    | succ => exact SeedSymbols.table (checkedBinary _)
  have cap : Promotion S := promoteSpace.fits _ (Nat.le_refl _)
  let i : Fin S.arity := ⟨0,Nat.lt_trans (by decide : 0 < 3) cap.scan.wide⟩
  let p := Slot.marker S.arity
  let q := S.auxiliary i
  have left : S.compiled Γ (arm k u) p := by unfold Slot.compiled p; rw [Slot.replaceMarker]; exact .refl _
  have right : S.compiled Γ (PathCode.table (address u)) q := by
    unfold Slot.compiled q
    rw [Slot.replaceAuxiliary]
    exact .refl _
  have src := LaunchCode.scanner cap.plain left
  have dst := LaunchCode.full cap.plain left right
  have v := directValid (xs := Scan.slots X Y) (Fin.cases hx (Fin.cases hy (fun j => Fin.elim0 j)))
  let pr := (promoteRule cap.scan p q).run ok v (ClaimCode.Path.fromEnv ctx)
  let t := Template.Row.cast pr (Template.pairMove 3
    (readWord cap.check src X Y) (readWord cap.check dst X Y)).symmEq

  have sy := SeedSymbols.move (Bridge.checkCode cap.check dst) (Slot.valid ok (checkAt (FixedBook.full p q)))
  have rd := applicationOk sy (consArgs hx (consArgs hy (nilArgs W)))
  have wd := equalsOk rd (Pattern.exprProof (fun j : Fin 0 => Fin.elim0 j) (fun j : Fin 0 => Fin.elim0 j) .one)
  exact ⟨_,applyRow ctx wd t.check h.check⟩

end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
