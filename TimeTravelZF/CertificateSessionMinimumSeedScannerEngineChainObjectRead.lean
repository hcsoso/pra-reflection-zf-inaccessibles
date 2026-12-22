import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainObjectInstance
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
set_option maxHeartbeats 95000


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


open ObjectRoom.Instantiate (output)
open TreeScan.Inst (keyTerm)
open Links (via liftTwo)
def objectProof (a b i c : Term n)
    (neg : Proof Δ (present c (Inst.denied a))) (eq : Proof Δ (.eq (Inst.result a i) b)) :
    Proof Δ (provesAt Rise.emptyScanner (ObjectCode.leaf a b i c) (TreeScan.push b c)) := by
  let h := TreeScan.push b c
  let rules := Reader.rules (.zero 3)
  let r := TreeScan.clash rules.clash (presentTail (tagTerm 8 b) (presentHead b c (Δ := Δ)))
    (presentHead (tagTerm 8 b) h)
  let e := (Inst.childEq (Δ := Δ) a i h).eqTrans
    (mapTwo .nodeCode (mapTwo .nodeCode (.refl (.numeral 8)) eq) (.refl h))
  exact Inst.intro rules.inst (Inst.principalEq a i h) e (presentTail b neg) (presentHead b c) r

def objectNode (a b i c : Term n) := GroupCode.operation ObjectCode.leaf a b i c
def objectReader (env : Proof Γ (envOk W G)) (sym : Proof Γ (symbolOk (.numeral 3) U))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B))
    (hi : Proof Γ (expression W I)) (hc : Proof Γ (expression W C))
    (neg : Row Γ W G (objectNegative A C)) (eq : Row Γ W G (equals (ObjectRoom.Instantiate.output A I) B)) :
    Row Γ W G (Carry.read U (objectNode A B I C) (added B C)) := by
  let v := four A B I C
  have ok : ∀ i, Proof Γ (expression W (v i)) := Fin.cases ha (Fin.cases hb (Fin.cases hi (Fin.cases hc (fun j => Fin.elim0 j))))
  let a : Term 4 := .var 0
  let b : Term 4 := .var 1
  let i : Term 4 := .var 2
  let c : Term 4 := .var 3
  let x := ObjectCode.leaf a b i c
  let y := TreeScan.push b c
  let P := present c (Inst.denied a)
  let Q := Formula.eq (Inst.result a i) b
  have law : Proof [] (.imp P (.imp Q (provesAt Rise.emptyScanner x y))) :=
    .impIntro (.impIntro (objectProof _ _ _ _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  have p : Row Γ W G (Pattern.form (direct v) P) := neg
  have q : Row Γ W G (Pattern.form (direct v) Q) := eq
  let t := liftTwo env ok law p q
  exact Rise.move env sym (Pattern.exprProof v ok x) (Pattern.exprProof v ok y)
    ((congrArg (Row Γ W G) (Layers.fixedEq v x y)).mpr t)

def endReader (env : Proof Γ (envOk W G)) (sym : Proof Γ (symbolOk (.numeral 3) U))
    (ha : Proof Γ (expression W A)) (hc : Proof Γ (expression W C))
    (pos : Row Γ W G (has A C)) (neg : Row Γ W G (seen true A C)) :
    Row Γ W G (Carry.read U (GroupCode.operation ObjectCode.bottom A C A C) C) := by
  let v := Scan.slots A C
  have ok : ∀ i, Proof Γ (expression W (v i)) := Fin.cases ha (Fin.cases hc (fun i => Fin.elim0 i))
  let a : Term 2 := .var 0
  let c : Term 2 := .var 1
  let x := clashCell a c
  have law : Proof [] (.imp (present c a) (.imp (present c (tagTerm 8 a))
      (provesAt Rise.emptyScanner x c))) :=
    .impIntro (.impIntro (TreeScan.clash (Reader.rules (.zero 3)).clash
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  let t := liftTwo env ok law pos neg
  exact Rise.move env sym (Pattern.exprProof v ok x) (Pattern.exprProof v ok c)
    ((congrArg (Row Γ W G) (Layers.fixedEq v x c)).mpr t)

end Contexts
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
