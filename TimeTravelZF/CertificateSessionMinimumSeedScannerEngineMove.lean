import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineTransfer
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Rise
open Program PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open TreeScan TreeScan.Travel Script.Scan
open Parameter.ScanTable
open Parameter.ScanTable.Lift (rises)
open Dynamic.Session.Prune (branch)
open Transfer Aux Aux.Replay
set_option maxRecDepth 9000
set_option maxHeartbeats 70000
set_option pp.maxSteps 120
variable {n : Nat} {Δ : List (Formula n)} {S : Slot 2}
variable {p q r s t u : Program 3} {x y z : Term n}

open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row)
open Assembly Safe
open ScanTable.FixedLookup (moveCheck)

def emptyScanner := Reader.scanner (.zero 3)
def emptyTest := provesAt emptyScanner (.var (n := 2) 0) (.var 1)
def earlierTest := children (.var (n := 1) 0)

theorem widthSame (a : Local p q) (b : Local p r) (e : a.width = b.width) (bs : List Book) :
    (shelves a bs).width = (shelves b bs).width := by
  induction bs with
  | nil => exact e
  | cons x xs ih => exact congrArg (Nat.max (book x).width) ih

theorem sameHead (a : Local p p) (b : Local r q) (c : Local r t) (h : b.width = c.width) :
    (a.both b).width = (a.both c).width := congrArg (Nat.max a.width) h

theorem sameBasic (p q : Program 3) : (basic p).width = (basic q).width := by
  unfold basic
  exact sameHead _ _ _ (sameHead _ _ _ (sameHead _ _ _ (show (empty p).width = (empty q).width from rfl)))

theorem sameSteps (a : Local p q) (b : Local p r) (e : a.width = b.width) :
    (steps a).width = (steps b).width := by
  unfold steps
  exact sameHead _ _ _ (sameHead _ _ _ (sameHead _ _ _ (sameHead _ _ _ (sameHead _ _ _ e))))

theorem readerWidth (p : Program 3) : (reader p).width = (reader (.zero 3)).width :=
  widthSame (steps (basic p)) (steps (basic (.zero 3))) (sameSteps _ _ (sameBasic _ _)) transferBooks

structure Room (S : Slot 2) : Prop where
  scan : Space S
  child : Slot.formulaPeak earlierTest < S.arity
  localWidth : (reader (.zero 3)).width ≤ S.arity
  old : Slot.formulaPeak emptyTest < S.arity
  plain : LaunchCode.Plain S
  check : Bridge.GateFits S

def reserve := max promoteSpace.width (max (Slot.formulaPeak earlierTest + 1)
  (max (reader (.zero 3)).width (Slot.formulaPeak emptyTest + 1)))

theorem leParts {a b c d e : Nat} (h : max a (max (b+1) (max c (d+1))) ≤ e) :
    a ≤ e ∧ b < e ∧ c ≤ e ∧ d < e := by omega

theorem room (S : Slot 2) (h : reserve ≤ S.arity) : Room S := by
  have t := leParts (a := promoteSpace.width) (b := Slot.formulaPeak earlierTest)
    (c := (reader (.zero 3)).width) (d := Slot.formulaPeak emptyTest) h
  have s := promoteSpace.fits S t.1
  exact ⟨s.scan,t.2.1,t.2.2.1,t.2.2.2,s.plain,s.check⟩

def lawOf (h : Room S) (p : Program 3) :
    Procedure S [] (.imp emptyTest (provesAt (Reader.scanner p) (.var 0) (.var 1))) :=
  let cap : Fits (reader p) S := ⟨h.scan,h.child,Nat.le_trans (Nat.le_of_eq (readerWidth p)) h.localWidth⟩
  .impIntro (moveCheck h.scan (transfer cap) (.logical (.premise .zero)))

variable {Γ : List (Formula 2)} {W G U A B : Term 2}

def fixedRead (a b : Term 2) := Pattern.form (direct (Scan.slots a b)) emptyTest
def move (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
    (a : Proof Γ (expression W A)) (b : Proof Γ (expression W B))
    (h : Row Γ W G (fixedRead A B)) :
    Row Γ W G (reads (ScannerCode.scanner U) A B) := by
  let S : Slot 2 := ⟨reserve,fun _ => U,fun _ => .zero⟩
  let r := room S (Nat.le_refl _)
  let p := Slot.marker S.arity
  have mark : S.compiled Γ U p := by unfold Slot.compiled p; rw [Slot.replaceMarker]; exact .refl _
  let scanner := LaunchCode.scanner r.plain mark
  let σ := Scan.slots A B
  let v := directValid (xs := σ) (Fin.cases a (Fin.cases b (fun j => Fin.elim0 j)))
  let y := (lawOf r p).run (fun _ => u) v (ClaimCode.Path.fromEnv ctx)
  let l := S.staticForm (Δ := Γ) (direct σ) emptyTest r.old
  let t := Template.Row.cast y (Template.pairMove 3 l (readWord r.check scanner A B)).symmEq
  let wd := Cut.validRead (SeedSymbols.scanner u) a b
  exact ⟨_,applyRow ctx wd t.check h.check⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Rise
