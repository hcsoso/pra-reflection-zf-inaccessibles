import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectGeneric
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

def result (o : Bool) (d b c τ ι : Term n) := first (backAt o d b c τ ι)
def rem (o : Bool) (d ι : Term n) := Term.binary .sub (depth o d) ι
def targetAt (o : Bool) (u d b c τ ι : Term n) :=
  Carry.read u (result o d b c τ ι) (current o d b c (rem o d ι))
def lawAt (o : Bool) (d b c τ ι : Term n) := Carry.wide (result o d b c τ ι) (number (.unary .succ d))

def reverseEq (h : Proof Δ (returning o d b c τ ι))
    (lt : Proof Δ (Internal.lower (depth o d) (.unary .succ ι))) :
    let z := state o d b c (rem o d (.unary .succ ι))
    Proof Δ (.eq (result o d b c τ (.unary .succ ι))
      (GroupCode.operation cutCell (Chains.payload o z) (TupleCode.ctx z) (Chains.leaf o z)
        (result o d b c τ ι))) := by
  intro z
  let j := rem o d (.unary .succ ι)
  have a := h.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (TupleCode.run (Chains.down o)) (posDiff lt) (.refl _))))).eqTrans (Chains.stackNext o d b c j))
  have step := (Sequence.next (Δ := Δ) ChainCode.back ι
    (cons τ (stack (state o d b c (depth o d))))).eqTrans (Chains.backEq _)
  have v := headEq a
  exact (headEq step).eqTrans (exprMove (equalFour (headEq v)
    (headEq (restEq v)) (restEq (restEq v)) (.refl _))
      (cutCell (.var 0) (.var 1) (.var 2) (.var 3)))

def lowerAt (lt : Proof Δ (Internal.lower d (.unary .succ ι))) :
    Proof Δ (Internal.lower d (.unary .succ (.binary .sub d (.unary .succ ι)))) :=
  replaceBound (.refl _) (posDiff lt) (withinOf ((addComm _ _).eqTrans (withinPrev lt)))

def step (env : Proof Δ (envOk (.unary .succ d) g)) (sym : Proof Δ (symbolOk (.numeral 3) u))
    (ready : Proof Δ (Chains.prepared d b c)) (ht : Proof Δ (expression (.unary .succ d) τ))
    (lt : Proof Δ (Internal.lower (depth o d) (.unary .succ ι)))
    (prev : Row Δ (.unary .succ d) g (targetAt o u d b c τ ι))
    (l : let x := state o d b c (rem o d (.unary .succ ι))
      Row Δ (.unary .succ d) g (Carry.read u (Chains.leaf o x) (added (Chains.payload o x) (TupleCode.ctx x)))) :
    Row Δ (.unary .succ d) g (targetAt o u d b c τ (.unary .succ ι)) := by
  have ret := (((Chains.reversePass o d b c τ ι).impElim ready).impElim ht).impElim (withinPrev lt)
  let j := rem o d (.unary .succ ι)
  have low := lowerAt lt
  have z := ((Chains.pass o _ _ _ j).impElim ready).impElim (withinPrev low)
  let r := prev.cast (moveRead (.refl _) ((moveCurrent (posDiff lt)).eqTrans (advanceCtx o d b c j)))
  let p := passCut env sym (advanceBody ready z low) z.conjRight.conjRight (Chains.advanceLeaf ready z low) ret.conjRight l r
  exact p.cast (moveRead (reverseEq ret lt).symmEq (.refl _))

def zeroEq (o : Bool) (d b c τ : Term n) : Proof Δ (.eq (result o d b c τ .zero) τ) :=
  headEq (Sequence.base ChainCode.back (cons τ (stack (state o d b c (depth o d)))))

def start (o : Bool) (d b : Term n) (p : Row Δ w g (Carry.read u τ (current o d b c (depth o d)))) :
    Row Δ w g (targetAt o u d b c τ .zero) :=
  p.cast (moveRead (zeroEq _ _ _ _ _).symmEq (moveCurrent (subZero _).symmEq))

def endAt (p : Row Δ w g (targetAt o u d b c τ (depth o d))) :
    Row Δ w g (Carry.read u (result o d b c τ (depth o d)) c) :=
  p.cast (moveRead (.refl _) ((moveCurrent (Closed.self _)).eqTrans (atZero _ _ _ _)))

def body (o : Bool) (d e : Term n) := Term.binary (if o then AuxCode.body else AuxCode.base) d e

def advance (plan : Channels.Plan k M) (env : Proof Δ (envOk (.unary .succ d) g))
    (adm : Proof Δ (Uniform.admissible d e)) (hz : Proof Δ (symbolOk (.numeral 3) z))
    (hc : Proof Δ (expression (.unary .succ d) c)) (ht : Proof Δ (expression (.unary .succ d) τ))
    (base : Row Δ (.unary .succ d) g (position o o d (body o d e) c .zero))
    (lt : Proof Δ (Internal.lower (depth o d) (.unary .succ ι)))
    (prev : Row Δ (.unary .succ d) g (targetAt o (active (production plan.dynamic) k z d e) d (body o d e) c τ ι)) :
    Row Δ (.unary .succ d) g (targetAt o (active (production plan.dynamic) k z d e) d (body o d e) c τ (.unary .succ ι)) := by
  have ready : Proof Δ (Chains.prepared d (body o d e) c) := by
    cases o
    · exact .conjIntro (Arity.base adm) hc
    · exact .conjIntro (Arity.body adm) hc
  let sym := safeActive (production plan.dynamic) k d e hz
  refine step env sym ready ht lt prev ?_
  cases o
  · exact numberRead plan env adm hz ready base (lowerAt lt)
  · exact sevenAt env sym ready base (lowerAt lt)

end Reverse
end Contexts
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
