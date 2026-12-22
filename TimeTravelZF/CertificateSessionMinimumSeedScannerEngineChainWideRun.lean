import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainWideCells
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
variable {Γ : List (Formula 2)} {W G A B C U V : Term 2}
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
variable {N I F : Term 2}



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
open ObjectWalk.DiagonalRead (ones getMark)
open Links (fits fitsEq moveFits)
open Links.Trace (moveLink ground proveBound)
open ObjectRoom.Instantiate (tagMove liftOne liftPair)
open TreeScan.Travel.Agreement.ObjectWalk (atSlot world)
variable {ι : Term n}

open Arity.TwoLevels (Cell guard accepts)
open Arity.Script (item)
open ObjectRoom (valid)
open Links (subFits)
open SeedDenotation (termProof pairOk)
namespace Plan

def prove (w i : Term n) (ok : Proof Δ (Arity.valid w x)) (scope : Proof Δ (ObjectRoom.valid o x))
    (env : Proof Δ (envOk a g)) (e : Proof Δ (.eq (Descent.room (.unary .succ w) i) a)) :
    Row Δ a g (fits (translate i x .zero) (number o)) := by
  let z := TreeScan.Travel.pair w (TreeScan.Travel.pair g i)
  have first := pairFields.left (Γ := Δ) w (TreeScan.Travel.pair g i)
  have rest := pairFields.right (Γ := Δ) w (TreeScan.Travel.pair g i)
  have c : Proof Δ (.eq (ctx z) g) := (mapOne .leftCode rest).eqTrans (pairFields.left _ _)
  have j : Proof Δ (.eq (offset z) i) := (mapOne .rightCode rest).eqTrans (pairFields.right _ _)
  have l : Proof Δ (.eq (width z) a) := (mapTwo .add (mapOne .succ first) j).eqTrans e
  let test := script.prove o (m := z) (d := .zero)
    (Arity.widen ((addZero (fst z)).eqTrans first).symmEq ok)
  let r := pass test ((mapTwo Context.valid c l).eqTrans env) scope
  exact ⟨_,r.check.eqTrans (mapTwo .nodeCode l (mapTwo .nodeCode c
    (moveFits (mapTwo Substitution.raise j (.refl _)) (.refl _))))⟩

def zero (env : Proof Δ (envOk (.unary .succ w) g)) (ok : Proof Δ (Arity.valid w x))
    (scope : Proof Δ (ObjectRoom.valid o x)) :
    Row Δ (.unary .succ w) g (fits (translate .zero x .zero) (number o)) :=
  prove w .zero ok scope env (addZero _)
end Plan

namespace Closed
open PRA.Specialize
def wrap (o ι x : Term n) := Formula.imp (ObjectRoom.valid o x) (ObjectRoom.valid o (Arity.wrap 11 ι x))
def start (o x : Term n) : Proof Δ (wrap o .zero x) :=
  .impIntro (ObjectRoom.move (Arity.baseEq _ _) (.logical (.premise .zero)))
def advance (h : Proof Δ (wrap o ι x)) : Proof Δ (wrap o (.unary .succ ι) x) :=
  .impIntro (ObjectRoom.move (Arity.nextEq _ _ _) (Bounds.transport (ObjectRoom.num _).symmEq
    ((PRA.under _ h).impElim (.logical (.premise .zero)))))
def all (o ι x : Term n) : Proof Δ (wrap o ι x) := by
  let A := wrap (rise o) (.var 0) (rise x)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.imp (.eq _ _) .falsum)) ?_ ?_
    · simp only [A,wrap,Arity.wrap,ObjectRoom.subValid,Formula.instantiate,Formula.subst,Term.subst_binary,
        dropRise,Term.subst,Fin.cases_zero]
      exact start _ _
    · simp only [A,wrap,Arity.wrap,ObjectRoom.subValid,atSuccessor,Formula.subst,Term.subst_binary,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (o := rise o) (x := rise x) (ι := .var 0) (.logical (.premise .zero)))
  simpa only [A,wrap,Arity.wrap,ObjectRoom.subValid,Formula.instantiate,Formula.subst,Term.subst_binary,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim ι h

def remaining (env : Proof Δ (envOk (.unary .succ w) g)) (lt : Proof Δ (Internal.lower w ι))
    (ok : Proof Δ (Arity.valid w x)) (scope : Proof Δ (ObjectRoom.valid o x)) :
    Row Δ (.unary .succ w) g (fits (translate ι (Arity.wrap 11 ι x) .zero) (number o)) :=
  Plan.prove (.binary .sub w ι) ι (((Arity.closeAll w ι x).impElim ok).impElim lt)
    ((all o ι x).impElim scope) env ((succAdd _ _).eqTrans (mapOne .succ ((addComm _ _).eqTrans lt)))

def scope (h : Proof Δ (ObjectRoom.valid (.unary .succ w) (.binary AuxCode.body w e))) :
    Proof Δ (ObjectRoom.valid (.unary .succ w) (.binary AuxCode.base w e)) := by
  let z := ObjectRoom.sealed h
  let a := ObjectRoom.Shifts.scope (.unary .succ w) z
  have q := ObjectRoom.Shifts.closed (Δ := Δ) (.unary .succ w) z
  exact ObjectRoom.move (binaryComp (AuxCode.wrap 10) _ _ (Scan.slots w e)
    (unaryComp .succ _ _ (.equation (.proj 0 _))) (.refl _))
    (ObjectRoom.widen (zeroAdd _) (ObjectRoom.move q.symmEq a))

def book (env : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (fits BookCode.book (number width)) := by
  have adm : Proof hypotheses (Uniform.admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  let q := remaining env (withinSelf _) (Arity.base adm) (scope Positive.scope)
  have ok := Eval.Closed.closedBase adm
  let t := Eval.Closed.bookRead env adm
  have eq := Stable.Forms.closed (Term.var (n := 2) 0) ok
  exact moveLink env (numeralOk _ _) (Quote.Embed.sym env t) (q.cast (moveFits eq.symmEq (.refl _)))

end Closed

end Wide
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
