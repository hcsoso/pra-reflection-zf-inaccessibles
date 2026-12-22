import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainCode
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

def aux (a g b : Term n) := Pattern.expr (args3 a g b) (cell (.var 0) (.var 1) (.var 2))
def goodAux (ha : Proof Δ (expression u a)) (hg : Proof Δ (expression u g))
    (hb : Proof Δ (expression u b)) : Proof Δ (expression u (aux a g b)) :=
  Pattern.exprProof (args3 a g b) (Fin.cases ha (Fin.cases hg (Fin.cases hb (fun i => Fin.elim0 i)))) _

def variables := args3 (.var (n := 6) 0) (.var 1) (.var 2)
def compare (h : compiled S Γ U p) (x y z a g b : Term 2) :
    Proof Γ (.eq (apply3 U x y z) (S.expr (six x y z a g b) (.app p variables))) :=
  Slot.compiled.application (σ := six x y z a g b) (v := variables) h
    (Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _) (fun i => Fin.elim0 i))))

def output (h : compiled S Γ U p) (room : Room S) (x y z a g b : Term 2) :
    Proof Γ (.eq (hit U x y z) (S.form (direct (six x y z a g b)) (.eq (.app p variables) .one))) :=
  Template.pairMove 1 (compare h x y z a g b)
    (S.staticTerm _ .one (Nat.lt_of_lt_of_le (by decide) room.plain.scan.wide))


def static (room : Room S) (x y z a g b : Term 2) :
    Proof Γ (.eq (aux a g b) (S.expr (six x y z a g b) (cell (.var 3) (.var 4) (.var 5)))) := by
  let t := cell (.var (n := 6) 3) (.var 4) (.var 5)
  have small : Slot.termPeak t < S.arity :=
    (Nat.max_lt.mp (Nat.max_lt.mp room.law).1).2
  exact S.staticTerm (six x y z a g b) t small


def fire (room : Room S) (ok : S.Good Γ)
    (l : compiled S Γ (constCode U) p) (r : compiled S Γ (constCode V) q)
    (v : Admissible Γ (direct (six X Y Z A C B)) W) (ctx : Proof Γ (envOk W G))
    (ex : Row Γ W G (S.form (direct (six X Y Z A C B)) (.eq (.var 0) (cell (.var 3) (.var 4) (.var 5)))))
    (ea : Row Γ W G (S.form (direct (six X Y Z A C B)) (.eq (.app p variables) (.var 3))))
    (eb : Row Γ W G (S.form (direct (six X Y Z A C B)) (.eq (.app q variables) (.var 5)))) :
    Row Γ W G (hit (ScannerCode.closed U V) X Y Z) := by
  let τ := direct (six X Y Z A C B)
  let env := ClaimCode.Path.fromEnv ctx
  have ruleAt := (useRule room p q (.var (n := 6) 0) (.var 1) (.var 2) (.var 3)
    (.var 4) (.var 5)).run ok v env
  have s := Template.mp (S := S.scope ok) (e := (show S.language.E 6 from τ))
    (show (S.scope ok).Valid (m := 6) τ W from v) env ruleAt ex
  have s₁ := Template.mp (S := S.scope ok) (e := (show S.language.E 6 from τ))
    (show (S.scope ok).Valid (m := 6) τ W from v) env s ea
  have s₂ := Template.mp (S := S.scope ok) (e := (show S.language.E 6 from τ))
    (show (S.scope ok).Valid (m := 6) τ W from v) env s₁ eb
  exact Row.cast s₂ (output (code room l r) room X Y Z A C B).symmEq

def trigger (room : Room S) (ok : S.Good Γ)
    (l : compiled S Γ (constCode U) p) (r : compiled S Γ (constCode V) q)
    (hu : Proof Γ (symbolOk (.numeral 2) U)) (hv : Proof Γ (symbolOk (.numeral 2) V))
    (hg : Proof Γ (expression W C)) (ctx : Proof Γ (envOk W G))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z)) :
    Row Γ W G (hit (ScannerCode.closed U V) (aux (run U) C (run V)) Y Z) := by
  let a := run U
  let b := run V
  let x := aux a C b
  have ha := runOk W hu
  have hb := runOk W hv
  have hx := goodAux ha hg hb
  let σ := six x Y Z a C b
  let τ := direct σ
  have h : Ready Γ W G x Y Z := ⟨ctx,hx,hy,hz⟩
  have v := directValid (xs := σ) (Fin.cases hx (Fin.cases hy (Fin.cases hz (Fin.cases ha
    (Fin.cases hg (Fin.cases hb (fun i => Fin.elim0 i)))))))
  have ea : Row Γ W G (S.form τ (.eq (.app p variables) (.var 3))) :=
    (applyZero h hu).cast (Template.pairMove 1 (compare l x Y Z a C b) (.refl _))
  have eb : Row Γ W G (S.form τ (.eq (.app q variables) (.var 5))) :=
    (applyZero h hv).cast (Template.pairMove 1 (compare r x Y Z a C b) (.refl _))
  let t := cell (.var (n := 6) 3) (.var 4) (.var 5)
  have et : Proof Γ (.eq x (S.expr σ t)) := static room x Y Z a C b
  have ref : Row Γ W G (equals x x) := ⟨_,reflRow ctx hx⟩
  have ex : Row Γ W G (S.form τ (.eq (.var 0) t)) :=
    ref.cast (Template.pairMove 1 (.refl x) et)
  exact fire (A := a) (B := b) (C := C) (X := x) room ok l r v ctx ex ea eb

def slot (u v : Term 2) : Slot 2 :=
  ⟨capacity.width, fun | 0 => constCode u | _+1 => constCode v, fun _ => .zero⟩

def closedGate (hu : Proof Γ (symbolOk (.numeral 2) U)) (hv : Proof Γ (symbolOk (.numeral 2) V))
    (hg : Proof Γ (expression W C)) (ctx : Proof Γ (envOk W G))
    (hy : Proof Γ (expression W Y)) (hz : Proof Γ (expression W Z)) :
    Row Γ W G (hit (ScannerCode.closed U V) (aux (run U) C (run V)) Y Z) := by
  let T := slot U V
  have room : Room T := capacity.fits T (Nat.le_refl _)
  have zero := fixedSymbol (Δ := Γ) (.zero 3)
  have ok : T.Good Γ := fun
    | 0 => SeedSymbols.callTwo hu zero zero
    | _+1 => SeedSymbols.callTwo hv zero zero
  let j : Fin T.arity := ⟨0,Nat.lt_trans (by decide : 0 < 3) room.plain.scan.wide⟩
  have l : compiled T Γ (constCode U) (Slot.marker T.arity) := by
    unfold compiled
    rw [Slot.replaceMarker]
    exact .refl _
  have r : compiled T Γ (constCode V) (T.auxiliary j) := by
    unfold compiled
    rw [Slot.replaceAuxiliary]
    exact .refl _
  exact trigger room ok l r hu hv hg ctx hy hz

end Volumes
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
