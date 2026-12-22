import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainNine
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




def node (a b i g : Term n) := GroupCode.operation ChainCode.left a b i g
def negative (a g : Term n) := Pattern.form (direct (Scan.slots a g)) (Travel.mem (.var 1) (deny (.var 0)))
def packet (x y z a b d g : Term n) : Fin 7 → Term n :=
  Fin.cases x (Fin.cases y (Fin.cases z (four a b d g)))
def symbol (p : Program 3) (x : Term n) := Term.ternary p x .zero .zero
def terms (x y z : Term n) (s : DynamicSite) := Formula.eq (.ternary s.test x y z) .one

def nodeOk (ha : Proof Δ (expression u a)) (hb : Proof Δ (expression u b))
    (hi : Proof Δ (expression u d)) (hg : Proof Δ (expression u g)) :
    Proof Δ (expression u (node a b d g)) :=
  Sequence.assemble _ ha hb hi hg

def siteCell := ChainCode.left (.var (n := 7) 3) (.var 4) (.var 5) (.var 6)
def siteMem := Travel.mem (.var (n := 7) 6) (deny (.var 3))

structure Room (S : Slot 2) : Prop where
  gt : 3 < S.arity
  law : Slot.formulaPeak schema < S.arity
  node : Slot.termPeak siteCell < S.arity
  mem : Slot.formulaPeak siteMem < S.arity

def capacity : Capacity Room := by derive_capacity

def symbolEq (h : compiled S Γ U p) (r : Room S) (v : Fin 7 → Term 2) :
    Proof Γ (.eq (applyAt U (v 0)) (S.expr v (symbol p (.var 0)))) := by
  let τ : Fin 3 → Term 7 := args3 (.var 0) .zero .zero
  have z := S.staticTerm (Δ := Γ) v .zero (Nat.lt_of_lt_of_le (by decide) r.gt)
  exact Slot.compiled.application (σ := v) (v := τ) h
    (Fin.cases (.refl _) (Fin.cases z (Fin.cases z (fun i => Fin.elim0 i))))

def triggerEq (h : compiled S Γ U s.test) (r : Room S) (v : Fin 7 → Term 2) :
    Proof Γ (.eq (hit U (v 0) (v 1) (v 2))
      (S.form (direct v) (terms (.var 0) (.var 1) (.var 2) s))) := by
  let τ : Fin 3 → Term 7 := args3 (.var 0) (.var 1) (.var 2)
  have z := S.staticTerm (Δ := Γ) v .one (Nat.lt_of_lt_of_le (by decide) r.gt)
  exact Template.pairMove 1 (Slot.compiled.application (σ := v) (v := τ) h
    (Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (.refl _) (fun i => Fin.elim0 i))))) z

def fire (room : Room S) (ok : S.Good Γ) (t : DynamicSite)
    (l : compiled S Γ U t.principal) (r : compiled S Γ V t.subject) (trigger : compiled S Γ F t.test)
    (v : Admissible Γ (direct (packet X Y Z A B D C)) W) (ctx : Proof Γ (envOk W G))
    (hx : Row Γ W G (equals X (node A B D C)))
    (ha : Row Γ W G (equals (applyAt U X) A))
    (hb : Row Γ W G (equals (applyAt V X) B))
    (h : Row Γ W G (negative A C)) : Row Γ W G (hit F X Y Z) := by
  let σ := packet X Y Z A B D C
  let τ := direct σ
  let env := ClaimCode.Path.fromEnv ctx
  have eq : Proof Γ (.eq (node A B D C) (S.expr σ siteCell)) := S.staticTerm σ siteCell room.node
  have ex : Row Γ W G (S.form τ (.eq (.var 0) siteCell)) :=
    hx.cast (Template.pairMove 1 (.refl _) eq)
  have ea : Row Γ W G (S.form τ (.eq (t.headAt (.var 0)) (.var 3))) :=
    ha.cast (Template.pairMove 1 (symbolEq l room σ) (.refl _))
  have eb : Row Γ W G (S.form τ (.eq (t.body (.var 0)) (.var 4))) :=
    hb.cast (Template.pairMove 1 (symbolEq r room σ) (.refl _))
  have hm : Row Γ W G (S.form τ siteMem) :=
    h.cast (S.staticForm τ siteMem room.mem)
  have ruleAt := (introRule room.gt room.law t (.var (n := 7) 0) (.var 1) (.var 2) (.var 3)
    (.var 4) (.var 5) (.var 6)).run ok v env
  have r0 := Template.mp (S := S.scope ok) (e := (show S.language.E 7 from τ))
    (show (S.scope ok).Valid (m := 7) τ W from v) env ruleAt ex
  have r1 := Template.mp (S := S.scope ok) (e := (show S.language.E 7 from τ))
    (show (S.scope ok).Valid (m := 7) τ W from v) env r0 ea
  have r2 := Template.mp (S := S.scope ok) (e := (show S.language.E 7 from τ))
    (show (S.scope ok).Valid (m := 7) τ W from v) env r1 eb
  have r3 := Template.mp (S := S.scope ok) (e := (show S.language.E 7 from τ))
    (show (S.scope ok).Valid (m := 7) τ W from v) env r2 hm
  exact Row.cast r3 (triggerEq trigger room σ).symmEq

end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
