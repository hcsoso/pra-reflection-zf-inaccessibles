import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainReady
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

def slotAt (a : Term n) (lt : Proof Δ (Internal.lower d (.unary .succ x))) :
    Proof Δ (atSlot (world a ObjectWalk.Joint.probe (ones d) (ones d)) a x x) := by
  have e := (getMark lt).symmEq
  exact (ObjectWalk.start _ _ _ _).give (ObjectWalk.fromZero
    (Occurrence.transport e e ObjectWalk.Joint.probeOne))

def dual (j : Nat) (lt : j < 3) (l : Proof Δ (Internal.lower d (.unary .succ x)))
    (r : Proof Δ (Internal.lower d (.unary .succ y))) :
    Proof Δ (accepts d (joinCode j x y)) :=
  ObjectWalk.DiagonalRead.write (ObjectWalk.makePair j lt _ (slotAt _ l) (slotAt _ r))

def single (j : Nat) (lt : 3 ≤ j) (hi : j ≤ 4) (l : Proof Δ (Internal.lower d (.unary .succ x))) :
    Proof Δ (accepts d (tagTerm j x)) :=
  ObjectWalk.DiagonalRead.write (ObjectWalk.makeSingle j lt hi _ (slotAt _ l))

def row (a : Term n) (l : Proof Δ (Internal.lower d (.unary .succ y))) :
    Proof Δ (accepts d (joinCode 5 a y)) :=
  ObjectWalk.DiagonalRead.write (ObjectWalk.makeRow _ _ _ (slotAt _ l))

def doubleRead (env : Proof Δ (envOk w g)) (j : Nat) (lt : j < 3)
    (l : Proof Δ (Internal.lower d (.unary .succ x))) (r : Proof Δ (Internal.lower d (.unary .succ y))) :
    Row Δ w g (fits (tag j (pair (target x) (target y))) (number d)) := by
  let z := Quote.tag env j (Quote.join env (Quote.same env (numeralOk w x)) (Quote.same env (numeralOk w y)))
  exact moveLink env (numeralOk _ _) (Quote.Embed.sym env z) (ground env (dual j lt l r))

def singleRead (env : Proof Δ (envOk w g)) (j : Nat) (lt : 3 ≤ j) (hi : j ≤ 4)
    (l : Proof Δ (Internal.lower d (.unary .succ x))) :
    Row Δ w g (fits (tag j (target x)) (number d)) := by
  let z := Quote.tag env j (Quote.same env (numeralOk w x))
  exact moveLink env (numeralOk _ _) (Quote.Embed.sym env z) (ground env (single j lt hi l))

def rowRead (env : Proof Δ (envOk w g)) (ha : Proof Δ (expression w a))
    (lt : Proof Δ (Internal.lower d (.unary .succ y))) :
    Row Δ w g (fits (tag 5 (pair a (target y))) (number d)) := by
  let v := four (number d) (number y) a a
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases (numeralOk _ _) (Fin.cases (numeralOk _ _) (Fin.cases ha (Fin.cases ha (fun j => Fin.elim0 j))))
  let r := joinCode 5 (.var (n := 4) 2) (.var 1)
  have law : Proof [] (.imp (Internal.lower (.var 0) (.unary .succ (.var 1))) (accepts (.var 0) r)) :=
    .impIntro (row _ (.logical (.premise .zero)))
  have h := Links.via env ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)
    (proveBound (a := a) env lt)
  exact ((congrArg (Row Δ w g) (fitsEq v r (.var 0))).mpr h).cast
    (moveFits (liftPair 5 v (.var 2) (.var 1)).symmEq (.refl _))

def arithmeticRead (env : Proof Δ (envOk w g)) (j : Nat) (lo : 5 < j) (hi : j < 8)
    (ha : Proof Δ (expression w a)) (d : Term n) :
    Row Δ w g (fits (tag j a) (number d)) := by
  let v := Scan.slots a (number d)
  have ok : ∀ i, Proof Δ (expression w (v i)) := Fin.cases ha (Fin.cases (numeralOk _ _) (fun i => Fin.elim0 i))
  have law : Proof (n := 2) [] (accepts (.var 1) (tagTerm j (.var 0))) :=
    ObjectWalk.DiagonalRead.write (ObjectWalk.makeNumberAtom j lo hi _ _ _ _ _)
  let h := Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law
  exact ((congrArg (Row Δ w g) (fitsEq v (tagTerm j (.var 0)) (.var 1))).mpr h).cast
    (moveFits (liftOne j v (.var 0)).symmEq (.refl _))

end Wide
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
