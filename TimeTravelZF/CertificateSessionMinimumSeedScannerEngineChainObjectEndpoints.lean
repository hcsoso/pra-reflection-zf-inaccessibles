import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectWrap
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



def translateEq (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (translate .zero a .zero) (translate .zero b .zero)) :=
  mapTwo Substitution.raise (.refl _) (mapTwo InstanceCode.formulaP e (.refl _))

def objectZero (env : Proof hypotheses (envOk width G)) (k : Nat)
    (scope : Proof hypotheses (ObjectRoom.valid width ObjectCode.body)) :
    Row hypotheses width G (position true true (.var 0) ObjectCode.body (ObjectCode.start k) .zero) := by
  let p := lastNumber env (Chains.startOK k) (numberZero true env k)
  have e : Proof hypotheses (.eq (.binary AuxCode.base (.var 0) (.var 1)) (Arity.wrap 10 width ObjectCode.body)) :=
    binaryComp (AuxCode.wrap 10) _ _ (Scan.slots (.var 0) (.var 1))
      (unaryComp .succ _ _ (.equation (.proj 0 _))) (.refl _)
  let b := ObjectRoom.Shifts.closed width (ObjectRoom.sealed scope)
  exact initial true (p.cast (move true (translateEq (e.eqTrans b.symmEq)) (.refl _)))

def objectLast (env : Proof Δ (envOk (.unary .succ d) g)) (ready : Proof Δ (Chains.prepared d b c))
    (scope : Proof Δ (ObjectRoom.valid (.unary .succ d) b))
    (base : Row Δ (.unary .succ d) g (position true true d b c .zero)) :
    Row Δ (.unary .succ d) g (seen true (translate .zero b .zero) (current true d b c (.unary .succ d))) := by
  let p := positionAt env ready base (ι := .unary .succ d) (withinSelf _)
  let a := (mapThree RenameCode.rename (Arity.baseEq 10 b) (.refl .zero) (.refl .zero)).eqTrans
    (ObjectRoom.Shifts.zero scope)
  let e := (prevMove true (Closed.self (.unary .succ d)) (.refl b)).eqTrans (translateEq a)
  exact p.cast (move true e (.refl _))

def objectTag (h : Proof Δ (before true d b c ι)) (lt : Proof Δ (Internal.lower (.unary .succ d) (.unary .succ ι))) :
    let x := state true d b c ι
    Proof Δ (.eq (prev true (.binary .sub (.unary .succ d) ι) b) (SeedDenotation.tag 10 (ObjectCode.lhs x))) := by
  intro x
  have e := Chains.remaining h lt
  have a := (mapTwo (AuxCode.wrap 10) e (.refl (first (rest x)))).eqTrans (Arity.nextEq _ _ _)
  have l := (mapThree RenameCode.rename a (.refl .zero) (.refl (first x))).eqTrans (Arity.Rename.step10 _ _ _)
  exact (prevMove true h.conjLeft.symmEq h.conjRight.conjLeft.symmEq).eqTrans
    ((mapTwo Substitution.raise (.refl .zero)
      ((mapTwo InstanceCode.formulaP l (.refl .zero)).eqTrans (Arity.Instance.step10 _ _))).eqTrans (raiseTag _ _ _))

def objectNegative (a c : Term n) :=
  Pattern.form (direct (Scan.slots a c)) (present (.var 1) (TreeScan.Inst.denied (.var 0)))

def objectAt (h : Proof Δ (before true d b c ι)) (lt : Proof Δ (Internal.lower (.unary .succ d) (.unary .succ ι)))
    (p : Row Δ w g (position true true d b c ι)) :
    let x := state true d b c ι
    Row Δ w g (objectNegative (ObjectCode.lhs x) (TupleCode.ctx x)) := by
  intro x
  let v := Scan.slots (ObjectCode.lhs x) (TupleCode.ctx x)
  have e := (objectTag h lt).eqTrans (NumericOnly.tagEq 10 v (.var 0))
  let a := p.cast (move true e (.refl (Pattern.expr v (.var 1))))
  rw [seenEq] at a
  exact a

end Contexts
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
