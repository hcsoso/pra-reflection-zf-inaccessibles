import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainWideLeaf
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

def taggedRead (env : Proof Δ (envOk w g)) (j : Nat) (hj : j = 8 ∨ j = 11)
    (ha : Proof Δ (expression w a)) (r : Row Δ w g (fits a (number d))) :
    Row Δ w g (fits (tag j a) (number d)) := by
  let v := Scan.slots a (number d)
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases ha (Fin.cases (numeralOk _ _) (fun i => Fin.elim0 i))
  have law : Proof (n := 2) [] (.imp (accepts (.var 1) (.var 0)) (accepts (.var 1) (tagTerm j (.var 0)))) := by
    by_cases h : j = 8
    · subst j
      exact .impIntro (ObjectWalk.DiagonalRead.deny (.logical (.premise .zero)))
    · have h' : j = 11 := by omega
      subst j
      exact .impIntro (ObjectWalk.DiagonalRead.write (ObjectWalk.Pass.quantifyNumber
        (ObjectWalk.DiagonalRead.read (.logical (.premise .zero)))))
  let h := Links.via env ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)
    ((congrArg (Row Δ w g) (fitsEq v (.var 0) (.var 1))).mp r)
  exact ((congrArg (Row Δ w g) (fitsEq v (tagTerm j (.var 0)) (.var 1))).mpr h).cast
    (moveFits (liftOne j v (.var 0)).symmEq (.refl _))

def binderRead (env : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (r : Row Δ w g (fits a (number (.unary .succ d)))) :
    Row Δ w g (fits (tag 10 a) (number d)) := by
  let v := Scan.slots a (number d)
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases ha (Fin.cases (numeralOk _ _) (fun i => Fin.elim0 i))
  have law : Proof (n := 2) [] (.imp (accepts (.unary .succ (.var 1)) (.var 0))
      (accepts (.var 1) (tagTerm 10 (.var 0)))) :=
    .impIntro (WidthScan.Capped.closeBinder (.logical (.premise .zero)))
  let p := r.cast (moveFits (.refl _) (Carry.numberSucc _))
  let h := Links.via env ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)
    ((congrArg (Row Δ w g) (fitsEq v (.var 0) (.unary .succ (.var 1)))).mp p)
  exact ((congrArg (Row Δ w g) (fitsEq v (tagTerm 10 (.var 0)) (.var 1))).mpr h).cast
    (moveFits (liftOne 10 v (.var 0)).symmEq (.refl _))

def joinRead (env : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (l : Row Δ w g (fits a (number d))) (r : Row Δ w g (fits b (number d))) :
    Row Δ w g (fits (tag 9 (pair a b)) (number d)) :=
  (Links.Trace.joined env ha hb l r).cast (moveFits (Groups.joinEq a b) (.refl _))

def trTag (i : Term n) (j : Nat) (e : Proof Δ (.eq (Arity.Instance.tr x d) (tag j a))) :
    Proof Δ (.eq (translate i x d) (tag j (raised i a))) :=
  (mapTwo Substitution.raise (.refl _) e).eqTrans (raiseTag i j _)
def trPair (i : Term n) (j : Nat) (e : Proof Δ (.eq (Arity.Instance.tr x d) (tag j (pair a b)))) :
    Proof Δ (.eq (translate i x d) (tag j (pair (raised i a) (raised i b)))) :=
  (trTag i j e).eqTrans (tagMove _ (raisePair _ _ _))

end Wide
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
