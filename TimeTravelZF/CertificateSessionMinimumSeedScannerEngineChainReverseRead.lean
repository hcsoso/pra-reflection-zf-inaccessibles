import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainReverseStep
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialLaw
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedRead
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
namespace Eval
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

open PathFold.Packed
open Quote (Link)
variable {T : Slot n}

open ClaimCode.Path (raised raiseApp raiseRef vectorCons vectorNil appMove)
open NumberSaved.Action (bin uni raiseBin)
open SeedDenotation (tag arithmetic pair)
open SourceProgram.Checked.AllowanceRead (target)
open Fabric.Agree
open Translation (split)
variable {o j₀ k₀ : Term n}
attribute [local irreducible] Arithmetic.Certificate.program

open Template (pairMove)
open SourceProgram.Checked (AllowanceRead.call)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {m₀ : Nat} {t r₀ : Term 1} {ρ : Fin 1 → Term n}

variable {M : Nat}
open NumberSaved.Action (diag)
open SeedDenotation (boundVar localEq freeEq)

open TreeScan.Travel (fst snd)
open NumberSaved.Action (emit readBack total)
open ChainCode (translate)
variable {μ : Term n}

open Fabric (Triple firstOut secondOut second)
open DynamicSite (model)
variable {p₀ q₀ a₀ b₀ c₀ f₀ y₀ z₀ : Term n}

open Paired.Tape (selectZero selectSucc)
open Paired (variableAt port constant nearSite hitSite farSite savedProgram)

open SeedDescent.DepthFold (Check Contract Blueprint runSub)
open Paired.Tape (subApp)
open PathFold.Packed (Vector.Equal)
variable {r₁ r₂ : Term n} {v₀ v₁ : Fin 9 → Term n}

open SeedDescent.DepthFold.Contract (clause)

open Paired.Tape (renameVar renameBlank renameNext renameBoth)

namespace Contexts
open TupleCode (first rest stack)
open Chains (state before depth prepared advanceBody advanceSource advanceArg pass)
open Sequence (headEq restEq)
variable {o r : Bool} {ι : Term n}


open Links (subOp)
open Carry (subRead general)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PRA.Specialize
variable {τ₁ : Term n}

namespace Reverse
open Chains (backAt returning)
open Carry (exprMove equalFour moveRead moveWide)
variable {v₁₀ : Fin 8 → Term n}

theorem subSeen (σ : Fin n → Term m) :
    (seen r a c).subst σ = seen r (a.subst σ) (c.subst σ) := by
  rw [seen,Rename.plain,Carry.slotsSub]
  rfl

theorem subPosition (σ : Fin n → Term m) :
    (position o r d b c ι).subst σ =
      position o r (d.subst σ) (b.subst σ) (c.subst σ) (ι.subst σ) := by
  cases o <;> simp only [position,subSeen,prev,current,translate,Arity.wrap,depth,
    Chains.state,TupleCode.ctx,TupleCode.first,TupleCode.rest,Sequence.push,cons,Term.subst_unary,Term.subst_binary,
    Term.subst_ternary,Term.subst_zero,Bool.false_eq_true,↓reduceIte]

theorem subTarget (σ : Fin n → Term m) :
    (targetAt o u d b c τ ι).subst σ = targetAt o (u.subst σ) (d.subst σ) (b.subst σ)
      (c.subst σ) (τ.subst σ) (ι.subst σ) := by
  cases o <;> simp only [targetAt,result,rem,depth,current,subRead,backAt,stack,Chains.state,TupleCode.ctx,
    TupleCode.first,TupleCode.rest,Sequence.push,cons,Term.subst_unary,Term.subst_binary,Term.subst_zero,
    Bool.false_eq_true,↓reduceIte]

theorem subDepth (σ : Fin n → Term m) : (depth o d).subst σ = depth o (d.subst σ) := by
  cases o <;> simp only [depth,Term.subst_unary,Bool.false_eq_true,↓reduceIte]

variable (plan : Channels.Plan k M)
def setup (o : Bool) (v : Fin 8 → Term n) :=
  let d := v 1
  let w := Term.unary .succ d
  Formula.conj (.eq (v 0) (depth o d)) (.conj (envOk w (v 3)) (.conj (Uniform.admissible d (v 2))
    (.conj (symbolOk (.numeral 3) (v 4)) (.conj (expression w (v 5)) (.conj (expression w (v 6))
      (Assembly.checked (v 7) w (v 3) (position o o d (body o d (v 2)) (v 5) .zero)))))))

def stage (o : Bool) (v : Fin 8 → Term n) (i p : Term n) := Formula.conj (setup o v)
  (Assembly.checked p (.unary .succ (v 1)) (v 3) (targetAt o (active (production plan.dynamic) k (v 4) (v 1) (v 2))
    (v 1) (body o (v 1) (v 2)) (v 5) (v 6) i))

def iterator (o : Bool) : RowIteration 7 where
  claim := stage plan o
  free _ _ _ := .conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))) (.eq _ _)
  sub := by
    intro n m v i p σ
    simp only [stage,setup,subDepth,envOk,Uniform.admissible,symbolOk,expression,Assembly.checked,seq,cons,
      subPosition,body,subTarget,active,Engines.value,Carry.subEither,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,numberSubst]
  move := by
    intro n Γ v i a b e h
    exact .conjIntro h.conjLeft ((mapOne (course Base.proofStep) e).eqTrans h.conjRight)

def turn (o : Bool) : (iterator plan o).Step := by
  have h : Proof [(iterator plan o).input] (iterator plan o).input := .logical (.premise .zero)
  let ready := h.conjRight.conjLeft
  let env := ready.conjRight
  let adm := env.conjRight
  let sym := adm.conjRight
  let hc := sym.conjRight
  let ht := hc.conjRight
  let lt := replaceBound ready.conjLeft (.refl _) h.conjLeft
  let p := advance plan (o := o) env.conjLeft adm.conjLeft sym.conjLeft hc.conjLeft ht.conjLeft
    ⟨_,ht.conjRight⟩ lt ⟨_,h.conjRight.conjRight⟩
  exact ⟨_,.conjIntro ready p.check⟩

def through (o : Bool) (env : Proof Δ (envOk (.unary .succ d) g))
    (adm : Proof Δ (Uniform.admissible d e)) (hz : Proof Δ (symbolOk (.numeral 3) z))
    (hc : Proof Δ (expression (.unary .succ d) c)) (ht : Proof Δ (expression (.unary .succ d) τ))
    (base : Row Δ (.unary .succ d) g (position o o d (body o d e) c .zero))
    (p : Row Δ (.unary .succ d) g (Carry.read (active (production plan.dynamic) k z d e) τ
      (current o d (body o d e) c (depth o d)))) :
    Row Δ (.unary .succ d) g (Carry.read (active (production plan.dynamic) k z d e)
      (result o d (body o d e) c τ (depth o d)) c) := by
  let v : Fin 8 → Term n := Fin.cases (depth o d) (Arity.TwoLevels.seven d e g z c τ base.code)
  let a := start o d (body o d e) p
  have s : Proof Δ (setup o v) := .conjIntro (.refl _) (.conjIntro env (.conjIntro adm
    (.conjIntro hz (.conjIntro hc (.conjIntro ht base.check)))))
  have b : Proof Δ ((iterator plan o).claim v .zero a.code) := .conjIntro s a.check
  let r := (iterator plan o).finish (turn plan o) b
  exact endAt (o := o) (b := body o d e) (d := d) (τ := τ) ⟨_,r.conjRight⟩

end Reverse
end Contexts
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
