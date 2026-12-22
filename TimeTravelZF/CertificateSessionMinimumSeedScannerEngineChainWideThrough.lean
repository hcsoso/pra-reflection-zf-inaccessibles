import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainWideTerminals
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



namespace Wide
open ObjectWalk.DiagonalRead (accepts ones getMark)
open Links (fits fitsEq moveFits)
open Links.Trace (moveLink ground proveBound)
open ObjectRoom.Instantiate (tagMove liftOne liftPair)
open TreeScan.Travel.Agreement.ObjectWalk (atSlot world)
variable {ι : Term n}

open Links (opPick okFive)
open Carry (data5 wideEq moveWide)
open Chains (state depth before)
open Contexts.Reverse (result rem lawAt reverseEq lowerAt)

open Chains (advanceBody advanceSource advanceArg advanceLeaf)
open Contexts.Reverse (subDepth)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)

def step (o : Bool) (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Chains.prepared d b c)) (ht : Proof Δ (expression (.unary .succ d) τ))
    (scope : Proof Δ (ObjectRoom.valid (.unary .succ d) b))
    (lt : Proof Δ (Internal.lower (depth o d) (.unary .succ ι)))
    (prev : Row Δ (.unary .succ d) g (lawAt o d b c τ ι)) :
    Row Δ (.unary .succ d) g (lawAt o d b c τ (.unary .succ ι)) := by
  have ret := (((Chains.reversePass o d b c τ ι).impElim ready).impElim ht).impElim (withinPrev lt)
  let j := rem o d (.unary .succ ι)
  have low := lowerAt lt
  have z := ((Chains.pass o _ _ _ j).impElim ready).impElim (withinPrev low)
  let ok := Arity.move z.conjRight.conjLeft ready.conjLeft
  let sc := ObjectRoom.move z.conjRight.conjLeft scope
  let cap := TreeScan.replaceBound (.refl _) (Chains.remaining z low) (Chains.cap z low)
  let l := advanceSource ready z low
  let r := advanceBody ready z low
  let h := z.conjRight.conjRight
  refine (Links.cutWide env r h (advanceLeaf ready z low) ret.conjRight (numeralOk _ (.unary .succ d))
    ?_ ?_ prev).cast (moveWide (reverseEq ret lt).symmEq (.refl _))
  · cases o
    · exact Closed.remaining env (withinPrev cap) ok sc
    · exact Plan.zero env (Arity.Rename.preserve _ _ (Chains.objValid ok))
        (ObjectRoom.opened sc (withinPrev cap))
  · cases o
    · exact nine env l r (advanceArg z low) h _
    · exact seven env l r h cap

def stage (o : Bool) (v : Fin 6 → Term n) (i p : Term n) :=
  let w := Term.unary .succ (v 1)
  Formula.conj (.eq (v 0) (depth o (v 1))) (.conj (envOk w (v 2))
    (.conj (Chains.prepared (v 1) (v 3) (v 4)) (.conj (expression w (v 5))
      (.conj (ObjectRoom.valid w (v 3))
        (Assembly.checked p w (v 2) (lawAt o (v 1) (v 3) (v 4) (v 5) i))))))

def iterator (o : Bool) : RowIteration 5 where
  claim := stage o
  free _ _ _ := .conj (.eq _ _) (.conj (.eq _ _) (.conj (.conj (.imp (.eq _ _) .falsum) (.eq _ _))
    (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum) (.eq _ _)))))
  sub := by
    intro n m v i p σ
    simp only [stage,subDepth,envOk,expression,Chains.prepared,Arity.subValid,ObjectRoom.subValid,Assembly.checked,
      seq,cons,lawAt,Carry.subWide,Contexts.Reverse.result,Chains.backAt,TupleCode.stack,TupleCode.first,TupleCode.rest,Chains.state,
      Sequence.push,Carry.number,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]
  move := by
    intro n Γ v i a b e h
    let l := h.conjRight
    let r := l.conjRight
    let t := r.conjRight
    let s := t.conjRight
    exact .conjIntro h.conjLeft (.conjIntro l.conjLeft (.conjIntro r.conjLeft (.conjIntro t.conjLeft
      (.conjIntro s.conjLeft ((mapOne (course Base.proofStep) e).eqTrans s.conjRight)))))

def turn (o : Bool) : (iterator o).Step := by
  have h : Proof [(iterator o).input] (iterator o).input := .logical (.premise .zero)
  let a := h.conjRight
  let l := a.conjRight
  let r := l.conjRight
  let t := r.conjRight
  let s := t.conjRight
  let lt := TreeScan.replaceBound a.conjLeft (.refl _) h.conjLeft
  let p := step o l.conjLeft r.conjLeft t.conjLeft s.conjLeft lt ⟨_,s.conjRight⟩
  exact ⟨_,.conjIntro a.conjLeft (.conjIntro l.conjLeft (.conjIntro r.conjLeft (.conjIntro t.conjLeft
    (.conjIntro s.conjLeft p.check))))⟩

def through (o : Bool) (env : Proof Δ (envOk (.unary .succ d) g))
    (ready : Proof Δ (Chains.prepared d b c)) (ht : Proof Δ (expression (.unary .succ d) τ))
    (scope : Proof Δ (ObjectRoom.valid (.unary .succ d) b))
    (p : Row Δ (.unary .succ d) g (wide τ (number (.unary .succ d)))) :
    Row Δ (.unary .succ d) g (lawAt o d b c τ (depth o d)) := by
  let v : Fin 6 → Term n := Fin.cases (depth o d) (Fin.cases d (four g b c τ))
  let q := p.cast (moveWide (Contexts.Reverse.zeroEq o d b c τ).symmEq (.refl _))
  have a : Proof Δ ((iterator o).claim v .zero q.code) :=
    .conjIntro (.refl _) (.conjIntro env (.conjIntro ready (.conjIntro ht (.conjIntro scope q.check))))
  exact ⟨_,((iterator o).finish (turn o) a).conjRight.conjRight.conjRight.conjRight.conjRight⟩

def chain (k : Nat) (env : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (wide (ObjectCode.chain k) (number width)) := by
  have ready := Chains.objectOK k
  let endOk := (((Chains.pass true _ _ _ _).impElim ready).impElim (withinSelf _)).conjRight.conjRight
  let b := bottom env (Arity.Instance.zero ready.conjLeft) endOk width
  let a := through true env ready (Chains.finishOK k) Positive.scope b
  exact through false env (Chains.startOK k) (Chains.proofOK k) (Closed.scope Positive.scope) a

end Wide
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
