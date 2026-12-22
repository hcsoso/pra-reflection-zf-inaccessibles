import TimeTravelZF.CertificateSessionMinimumSeedProposalCode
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
open SeedSymbols (either)
variable {Γ : List (Formula 2)} {w a b c x y : Term 2}

def apply3 (x a b c : Term n) := appCode (.numeral 3) x (cons a (cons b (cons c .zero)))

def hit (x a b c : Term n) := equals (apply3 x a b c)
  (Pattern.expr (fun j : Fin 0 => Fin.elim0 j) (.one (n := 0)))

def mix (p q : Program 3) (σ : Fin 3 → Term n) :
    ArithmeticRow Δ (.eq (.app (TreeScan.eitherP p q) σ)
      (TreeScan.choose (.app p σ) (.app q σ))) := by
  have z : ArithmeticRow Δ (.eq (.app (.zero 3) σ) .zero) := ⟨.equation (.zero σ),fun _ _ => trivial⟩
  have o := ArithmeticRow.unaryApp .succ z
  have l := ArithmeticRow.refl (Δ := Δ) (.app p σ)
  have r := ArithmeticRow.refl (Δ := Δ) (.app q σ)
  exact .ternaryApp .ifZero
    (.ternaryApp .ifZero (.binaryApp .sub l o)
      (.ternaryApp .ifZero (.binaryApp .sub o l) o z) z) r o

def rule (p q : Program 3) (right : Bool) {S : Slot 2} (gt : 3 < S.arity) :
    Procedure S (m := 3) [] (.imp (.eq (.app (if right then q else p) Term.var) .one)
      (.eq (.app (TreeScan.eitherP p q) Term.var) .one)) := by
  refine .impIntro (.chainEq gt (.small gt (mix p q _)) ?_)
  cases right with
  | false => exact (switchAt gt _ _).conjLeft.impElim (.logical (.premise .zero))
  | true => exact (rightAt gt _ _).impElim (.logical (.premise .zero))

def choiceSlot (x y : Term 2) : Slot 2 :=
  ⟨LaunchCode.capacity.width,fun | 0 => x | _+1 => y,fun _ => .zero⟩

def args3 (a b c : Term n) : Fin 3 → Term n := Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))

def align {S : Slot 2} {p : Program 3} (gt : 3 < S.arity)
    (h : S.compiled Γ x p) :
    Proof Γ (.eq (hit x a b c)
      (S.form (ClaimCode.Path.ArithmeticRead.direct (args3 a b c)) (.eq (.app p Term.var) .one))) := by
  let σ := args3 a b c
  have l := Slot.compiled.application (σ := σ) (v := Term.var) h (fun i => .refl _)
  have r := S.staticTerm (Δ := Γ) σ .one (Nat.lt_of_lt_of_le
    (by decide : Slot.termPeak (.one (n := 3)) < 4) gt)
  exact Template.pairMove 1 l r

def eitherRule (G : Ambient Γ w) (right : Bool)
    (u : Proof Γ (symbolOk (.numeral 3) x)) (v : Proof Γ (symbolOk (.numeral 3) y))
    (ha : Proof Γ (expression w a)) (hb : Proof Γ (expression w b)) (hc : Proof Γ (expression w c)) :
    Row Γ w (G.tail 0) (arrow (hit (if right then y else x) a b c)
      (hit (PathCode.either 3 x y) a b c)) := by
  let S := choiceSlot x y
  have ok : S.Good Γ := fun | 0 => u | _+1 => v
  have room : LaunchCode.Plain S := LaunchCode.capacity.fits _ (Nat.le_refl _)
  have gt := room.scan.wide
  let i : Fin S.arity := ⟨0,Nat.lt_trans (by decide : 0 < 3) gt⟩
  let p := Slot.marker S.arity
  let q := S.auxiliary i
  have l : S.compiled Γ x p := by unfold Slot.compiled p; rw [Slot.replaceMarker]; exact .refl _
  have r : S.compiled Γ y q := by unfold Slot.compiled q; rw [Slot.replaceAuxiliary]; exact .refl _

  have ch : S.compiled Γ (if right then y else x) (if right then q else p) := by
    cases right
    · exact l
    · exact r
  have valid := directValid (xs := args3 a b c)
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (fun j => Fin.elim0 j))))
  let out := (rule p q right gt).run ok valid G
  exact Template.Row.cast out (Template.pairMove 3 (align (a := a) (b := b) (c := c) gt ch) (align (a := a) (b := b) (c := c) gt (LaunchCode.either room l r))).symmEq

variable {g : Term 2}

def hitOk (u : Proof Γ (symbolOk (.numeral 3) x))
    (ha : Proof Γ (expression w a)) (hb : Proof Γ (expression w b)) (hc : Proof Γ (expression w c)) :
    Proof Γ (well w (hit x a b c)) :=
  equalsOk (applicationOk u (consArgs ha (consArgs hb (consArgs hc (nilArgs w)))))
    (Pattern.exprProof _ (fun j => Fin.elim0 j) .one)

def eitherAt (right : Bool) (ctx : Proof Γ (envOk w g))
    (u : Proof Γ (symbolOk (.numeral 3) x)) (v : Proof Γ (symbolOk (.numeral 3) y))
    (ha : Proof Γ (expression w a)) (hb : Proof Γ (expression w b)) (hc : Proof Γ (expression w c))
    (proof : Row Γ w g (hit (if right then y else x) a b c)) :
    Row Γ w g (hit (PathCode.either 3 x y) a b c) :=
  ⟨_,applyRow ctx (hitOk (SeedSymbols.either u v) ha hb hc)
    (eitherRule (ClaimCode.Path.fromEnv ctx) right u v ha hb hc).check proof.check⟩

end Safe
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
