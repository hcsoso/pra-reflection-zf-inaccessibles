import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainScalar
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


def uniMove (f : Program 1) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (uni f x) (uni f y)) :=
  appMove _ _ (mapTwo .nodeCode e (.refl _))

def binMove (f : Program 2) (e : Proof Δ (.eq x y)) (r : Proof Δ (.eq a b)) :
    Proof Δ (.eq (bin f x a) (bin f y b)) :=
  appMove _ _ (mapTwo .nodeCode e (mapTwo .nodeCode r (.refl _)))

def raiseUni (d : Term n) (f : Program 1) (x : Term n) :
    Proof Δ (.eq (raised d (uni f x)) (uni f (raised d x))) :=
  (raiseApp _ _ _ _).eqTrans (appMove _ _ ((vectorCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (vectorNil _))))

def stable (d : Term n) (e : Proof Δ (.eq x y)) (h : Proof Δ (.eq (raised d y) y)) :
    Proof Δ (.eq (raised d x) x) :=
  (mapTwo Substitution.raise (.refl _) e).eqTrans (h.eqTrans e.symmEq)

def zero (d : Term n) : Proof Δ (.eq (raised d (target .zero)) (target .zero)) := by
  let v : Fin 0 → Term n := Fin.elim0
  refine stable d (Quote.quoteZero (xs := v)) ?_
  exact (raiseApp _ _ _ _).eqTrans (appMove _ _ (vectorNil d))

def numeralNext (e : Proof Δ (.eq (raised d (target x)) (target x))) :
    Proof Δ (.eq (raised d (target (.unary .succ x))) (target (.unary .succ x))) :=
  stable d (AnswerCode.Route.Service.numeralStep x)
    ((raiseUni d .succ _).eqTrans (uniMove .succ e))

def numeral (d x : Term n) : Proof Δ (.eq (raised d (target x)) (target x)) := by
  let A := Formula.eq (raised (rise d) (target (.var 0))) (target (.var 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,ClaimCode.Path.raised,SourceProgram.Checked.AllowanceRead.target,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
        dropRise,Term.subst,Fin.cases_zero]
      exact zero _
    · simp only [A,ClaimCode.Path.raised,SourceProgram.Checked.AllowanceRead.target,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (numeralNext (d := rise d) (x := .var 0) (.logical (.premise .zero)))
  simpa only [A,ClaimCode.Path.raised,SourceProgram.Checked.AllowanceRead.target,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,
    dropRise,Term.subst,Fin.cases_zero] using h.allElim x

def fixedNum (d : Term n) (j : Nat) :
    Proof Δ (.eq (raised d (.numeral (Target.N j))) (.numeral (Target.N j))) :=
  stable d (TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Ground.unary Target.numerals j).symmEq (numeral _ _)

def lit (d : Term n) : Proof Δ (.eq (raised d (.numeral Base.Equations.literal)) (.numeral Base.Equations.literal)) := by
  rw [← Target.startNat]
  exact fixedNum d 0

def bound (d x : Term n) : Proof Δ (.eq (raised d (SeedDenotation.boundVar x)) (SeedDenotation.boundVar x)) :=
  (raiseApp _ _ _ _).eqTrans (appMove _ _ ((vectorCons _ _ _).eqTrans
    (mapTwo .nodeCode (lit d) ((vectorCons _ _ _).eqTrans (mapTwo .nodeCode (lit d) (vectorNil d))))))

def raiseTag (d : Term n) (j : Nat) (x : Term n) :
    Proof Δ (.eq (raised d (tag j x)) (tag j (raised d x))) :=
  (raiseBin d .nodeCode _ _).eqTrans (binMove .nodeCode (fixedNum d j) (.refl _))

def raisePair (d x y : Term n) :
    Proof Δ (.eq (raised d (pair x y)) (pair (raised d x) (raised d y))) :=
  raiseBin d .pairCode x y

end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
