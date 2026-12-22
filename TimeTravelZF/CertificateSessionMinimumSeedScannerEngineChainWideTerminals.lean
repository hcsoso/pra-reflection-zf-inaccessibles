import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainWideRun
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

def nine (env : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) (hx : Proof Δ (expression w x))
    (hc : Proof Δ (expression w c)) (d : Term n) :
    Row Δ w g (wide (GroupCode.operation ChainCode.left a b x c) (number d)) := by
  let v := data5 a b x c (number d)
  let ok := okFive ha hb hx hc (numeralOk _ d)
  let f := ChainCode.left (.var (n := 5) 1) (.var 2) (.var 3) (.var 4)
  have law : Proof [] (WidthScan.valid f (.var 0)) :=
    WidthScan.terminal (j := 9) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [opPick ChainCode.left _ _ _ _ (number d) f (by
    simp only [f,ChainCode.left,unaryCell,clashCell,Stock.cellTerm,tagTerm,Literal.numeral,push,deniedCtx,
      Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Pattern.substNum]
    rfl)]
  exact (congrArg (Row Δ w g) (wideEq v f (.var 0))).mpr
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)

def seven (env : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (lt : Proof Δ (Internal.lower d (.unary .succ x))) :
    Row Δ w g (wide (GroupCode.operation ObjectCode.leaf a b (number x) c) (number d)) := by
  let v := data5 a b (number x) c (number d)
  let ok := okFive ha hb (numeralOk _ x) hc (numeralOk _ d)
  let f := ObjectCode.leaf (.var (n := 5) 1) (.var 2) (.var 3) (.var 4)
  have law : Proof [] (.imp (Internal.lower (.var 0) (.unary .succ (.var 3))) (WidthScan.valid f (.var 0))) :=
    .impIntro (WidthScan.instanceAt (TreeScan.replaceBound (.refl _) (mapOne .succ (pairFields.right _ _).symmEq)
      (.logical (.premise .zero))))
  have l : Row Δ w g (Pattern.form (direct v) (Internal.lower (.var 0) (.unary .succ (.var 3)))) := by
    let y := Term.unary .succ (.var (n := 5) 3)
    let t := Term.binary .add y (.binary .sub (.var 0) y)
    let p := proveBound (a := a) env lt
    change Row Δ w g (equals (Pattern.expr v t) (number d))
    exact p
  rw [opPick ObjectCode.leaf _ _ _ _ (number d) f (by
    simp only [f,ObjectCode.leaf,unaryCell,clashCell,Stock.cellTerm,tagTerm,Inst.keyTerm,push,deniedCtx,
      Term.subst_binary,Term.subst_one,Term.subst_zero,Pattern.substNum]
    rfl)]
  exact (congrArg (Row Δ w g) (wideEq v f (.var 0))).mpr (Links.via env ok
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law) l)

def bottom (env : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (hc : Proof Δ (expression w c)) (d : Term n) :
    Row Δ w g (wide (GroupCode.operation ObjectCode.bottom a c a c) (number d)) := by
  let v := data5 a c a c (number d)
  let ok := okFive ha hc ha hc (numeralOk _ d)
  let f := ObjectCode.bottom (.var (n := 5) 1) (.var 2) (.var 3) (.var 4)
  have law : Proof [] (WidthScan.valid f (.var 0)) :=
    WidthScan.terminal (j := 0) _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [opPick ObjectCode.bottom _ _ _ _ (number d) f (by
    simp only [f,ObjectCode.bottom,clashCell,Stock.cellTerm,tagTerm,
      Term.subst_binary,Term.subst_zero,Pattern.substNum]
    rfl)]
  exact (congrArg (Row Δ w g) (wideEq v f (.var 0))).mpr
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)

end Wide
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
