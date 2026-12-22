import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainNineAccept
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



variable {w c e f τ l : Term n}


open PathFold.Packed PRA.Specialize
theorem subNegative (σ : Fin n → Term m) :
    (negative a c).subst σ = negative (a.subst σ) (c.subst σ) := by
  rw [negative,Rename.plain,Carry.slotsSub]
  rfl

theorem subComputed (f : DynamicSite → Program 3) (σ : Fin n → Term m) :
    (computed s u e l f x).subst σ =
      computed s (u.subst σ) (e.subst σ) (l.subst σ) f (x.subst σ) := by
  simp only [computed,applyAt,DynamicSite.safe,RootCode.guardThree,RootCode.guardTerm,appCode,cons,Term.subst_binary,
    Term.subst_ternary,Term.subst_one,Term.subst_zero,Pattern.substNum,Pattern.substExpr]
  rfl

def setup (s : DynamicSite) (w g z u e l a b d c x y v : Term n) :=
  (Formula.conj (envOk w g)
    (Formula.conj (symbolOk (.numeral 3) z)
    (Formula.conj (expression w a)
    (Formula.conj (expression w b)
    (Formula.conj (expression w d)
    (Formula.conj (expression w c)
    (Formula.conj (Internal.lower u (.unary .succ l))
    (Formula.conj (Assembly.checked x w g (negative a c))
    (Formula.conj (Assembly.checked y w g (equals (computed s u e l DynamicSite.principal (node a b d c)) a))
    (Assembly.checked v w g (equals (computed s u e l DynamicSite.subject (node a b d c)) b)))))))))))

theorem free : QuantifierFree (setup s w g z u e l a b d c x y v) :=
  (.conj (.eq _ _)
    (.conj (.eq _ _)
    (.conj (.eq _ _)
    (.conj (.eq _ _)
    (.conj (.eq _ _)
    (.conj (.eq _ _)
    (.conj (.eq _ _)
    (.conj (.eq _ _)
    (.conj (.eq _ _)
    (.eq _ _))))))))))

theorem subSetup (σ : Fin n → Term m) :
    (setup s w g z u e l a b d c x y v).subst σ =
      setup s (w.subst σ) (g.subst σ) (z.subst σ) (u.subst σ) (e.subst σ) (l.subst σ)
        (a.subst σ) (b.subst σ) (d.subst σ) (c.subst σ) (x.subst σ) (y.subst σ) (v.subst σ) := by
  simp only [setup,envOk,symbolOk,expression,Internal.lower,Assembly.checked,seq,cons,equals,
    Formula.subst,subNegative,subComputed,node,GroupCode.operation,Pattern.substExpr,Sequence.fourSub,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Pattern.substNum]

theorem subReadAt (k : Nat) (σ : Fin n → Term m) :
    (Carry.read (active (s.engines DynamicSite.wide) k z u e) (node a b d c) (added b c)).subst σ =
      Carry.read (active (s.engines DynamicSite.wide) k (z.subst σ) (u.subst σ) (e.subst σ))
        (node (a.subst σ) (b.subst σ) (d.subst σ) (c.subst σ)) (added (b.subst σ) (c.subst σ)) := by
  simp only [Carry.subRead,active,Carry.subEither,Engines.value,node,added,GroupCode.operation,
    Pattern.substExpr,Sequence.fourSub,Term.subst_ternary]

def acceptAll (s : DynamicSite) (k : Nat) (ctx : Proof Δ (envOk w g))
    (hz : Proof Δ (symbolOk (.numeral 3) z)) (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b)) (hi : Proof Δ (expression w d)) (hc : Proof Δ (expression w c))
    (lt : Proof Δ (Internal.lower u (.unary .succ l))) (h : Row Δ w g (negative a c))
    (r₁ : Row Δ w g (equals (computed s u e l DynamicSite.principal (node a b d c)) a))
    (r₂ : Row Δ w g (equals (computed s u e l DynamicSite.subject (node a b d c)) b)) :
    Row Δ w g (Carry.read (active (s.engines DynamicSite.wide) k z u e) (node a b d c) (added b c)) := by
  have p : Proof Δ (setup s w g z u e l a b d c h.code r₁.code r₂.code) :=
    (.conjIntro ctx
    (.conjIntro hz
    (.conjIntro ha
    (.conjIntro hb
    (.conjIntro hi
    (.conjIntro hc
    (.conjIntro lt
    (.conjIntro h.check
    (.conjIntro r₁.check
    r₂.check)))))))))
  refine Carry.general free _ _ _ ?_ p
  rw [subSetup,subReadAt]
  let σ := Carry.input n
  let H := setup s (w.subst σ) (g.subst σ) (z.subst σ) (u.subst σ) (e.subst σ) (l.subst σ)
    (a.subst σ) (b.subst σ) (d.subst σ) (c.subst σ) (h.code.subst σ) (r₁.code.subst σ) (r₂.code.subst σ)
  have t : Proof [H] H := .logical (.premise .zero)
  let r := t.conjRight
  let v := r.conjRight.conjRight.conjRight.conjRight.conjRight
  exact accept s k t.conjLeft r.conjLeft r.conjRight.conjLeft r.conjRight.conjRight.conjLeft
    r.conjRight.conjRight.conjRight.conjLeft r.conjRight.conjRight.conjRight.conjRight.conjLeft
    v.conjLeft ⟨_,v.conjRight.conjLeft⟩ ⟨_,v.conjRight.conjRight.conjLeft⟩ ⟨_,v.conjRight.conjRight.conjRight⟩

end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
