import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainPredecessor
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainStableForm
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


def atZero (o : Bool) (d b c : Term n) : Proof Δ (.eq (current o d b c .zero) c) :=
  headEq (restEq (restEq (Sequence.base (Chains.down o) (Sequence.push (depth o d) b c))))

def initial (o : Bool) (p : Row Δ w g (seen r (prev o (depth o d) b) c)) :
    Row Δ w g (position o r d b c .zero) :=
  p.cast (move r (prevMove o (subZero _).symmEq (.refl _)) (atZero _ _ _ _).symmEq)

def launch (r : Bool) (env : Proof Δ (envOk (.unary .succ u) g))
    (adm : Proof Δ (Uniform.admissible u e)) (hc : Proof Δ (expression (.unary .succ u) c)) :
    Row Δ (.unary .succ u) g (position false r u (.binary AuxCode.base u e)
      (Links.denied (run (.binary BookCode.bad u e)) c) .zero) := by
  let h := Closed.bookRead env adm
  have valid := Sequence.assemble (GroupCode.deny (.var 0) (.var 1) (.var 2) (.var 3)) h.left hc h.left hc
  exact initial false (recast env valid (Quote.cast h (.refl _) (Stable.Forms.closed u (Closed.closedBase adm))) (head r env h.left hc))

def numberZero (r : Bool) (env : Proof hypotheses (envOk width G)) (k : Nat) :
    Row hypotheses width G (position false r (.var 0) (.binary AuxCode.base (.var 0) (.var 1))
      (BookCode.start k) .zero) :=
  launch r env (.logical (.premise .zero)) (Groups.entryOk k)

def lastNumber (env : Proof Δ (envOk (.unary .succ d) g)) (ready : Proof Δ (Chains.prepared d b c))
    (base : Row Δ (.unary .succ d) g (position false r d b c .zero)) :
    Row Δ (.unary .succ d) g (seen r (translate .zero b .zero) (current false d b c d)) := by
  let p := positionAt env ready base (ι := d) (withinSelf _)
  have e := (prevMove false (Closed.self (Δ := Δ) d) (.refl b)).eqTrans
    (mapTwo Substitution.raise (.refl .zero) (mapTwo InstanceCode.formulaP (Arity.baseEq _ _) (.refl .zero)))
  exact p.cast (move r e (.refl _))

def numberTag (h : Proof Δ (before false d b c ι)) (lt : Proof Δ (Internal.lower d (.unary .succ ι))) :
    let x := state false d b c ι
    Proof Δ (.eq (prev false (.binary .sub d ι) b) (SeedDenotation.tag 11 (ChainCode.lhs x))) := by
  intro x
  have e := Chains.remaining h lt
  have a := (mapTwo (AuxCode.wrap 11) e (.refl (first (rest x)))).eqTrans (Arity.nextEq _ _ _)
  exact (prevMove false h.conjLeft.symmEq h.conjRight.conjLeft.symmEq).eqTrans
    ((mapTwo Substitution.raise (.refl (first x))
      ((mapTwo InstanceCode.formulaP a (.refl .zero)).eqTrans (Arity.Instance.step11 _ _))).eqTrans (raiseTag _ _ _))

def negativeAt (h : Proof Δ (before false d b c ι)) (lt : Proof Δ (Internal.lower d (.unary .succ ι)))
    (p : Row Δ w g (position false false d b c ι)) :
    let x := state false d b c ι
    Row Δ w g (Numerics.negative (ChainCode.lhs x) (TupleCode.ctx x)) := by
  intro x
  let v := Scan.slots (ChainCode.lhs x) (TupleCode.ctx x)
  have e := (numberTag h lt).eqTrans (NumericOnly.tagEq 11 v (.var 0))
  let a := p.cast (move false e (.refl (Pattern.expr v (.var 1))))
  rw [seenEq] at a
  exact a

def numberRead (plan : Channels.Plan k M) (env : Proof Δ (envOk (.unary .succ d) g))
    (adm : Proof Δ (Uniform.admissible d e)) (hz : Proof Δ (symbolOk (.numeral 3) z))
    (ready : Proof Δ (Chains.prepared d (.binary AuxCode.base d e) c))
    (base : Row Δ (.unary .succ d) g (position false false d (.binary AuxCode.base d e) c .zero))
    (lt : Proof Δ (Internal.lower d (.unary .succ ι))) :
    let x := state false d (.binary AuxCode.base d e) c ι
    Row Δ (.unary .succ d) g (Carry.read (active (production plan.dynamic) k z d e)
      (Chains.leaf false x) (added (ChainCode.rhs x) (TupleCode.ctx x))) := by
  intro x
  let h := ((Chains.pass false _ _ _ ι).impElim ready).impElim (withinPrev lt)
  let q := negativeAt h lt (positionAt env ready base (withinPrev lt))
  let rem := Chains.remaining h lt
  let hi := TreeScan.replaceBound (.refl _) rem (Chains.cap h lt)
  let eq := mapTwo (AuxCode.wrap 11) (.refl (ChainCode.dec x)) h.conjRight.conjLeft
  exact plan.accept env adm hi (.refl _) hz (advanceSource ready h lt) (advanceBody ready h lt)
    (advanceArg h lt) h.conjRight.conjRight
    (mapTwo Substitution.raise rem (mapTwo InstanceCode.formulaP eq (.refl _)))
    (mapTwo Substitution.raise (.refl _) (mapTwo InstanceCode.formulaP eq (.refl _)))
    (mapTwo .nodeCode (.refl _) rem) q

end Contexts
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
