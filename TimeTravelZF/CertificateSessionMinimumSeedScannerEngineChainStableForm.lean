import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainStableTerms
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
namespace Stable
open Bounds (inTerm)
variable {J : Formula 6}


open InstanceCode (formulaP)
open Arity.Script (Cell item guard)
open Arity.Instance (tr step0 step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 step11)
namespace Forms
def test := check formulaP
def scope (j : Fin 12) := [condition (.var (n := 6) 0),guard test j]
def cell (j : Fin 12) (r : action formulaP (.var 0) (.var 1) (item j (.var 2) (.var 3)) (scope j)) :
    Cell test j := by
  refine ⟨.zero,?_⟩
  rw [test,checkEq]
  exact .impIntro r

def ctx (j : Fin 12) : Proof (scope j) (condition (.var 0)) := .logical (.premise .zero)
def sideAt (j : Fin 12) : Proof (scope j) (guard test j) := PRA.under _ (.logical (.premise .zero))
def raw (_h : Proof Δ (condition z)) (x : Term n) : Proof Δ (fix (snd z) (target x)) :=
  numeral _ _
def readOne (j : Nat) (_h : Proof Δ (condition z)) (l : Proof Δ (fix (snd z) a))
    (e : Proof Δ (.eq (tr (cons (.numeral j) x) d) (SeedDenotation.tag j a))) :
    action formulaP z d (cons (.numeral j) x) Δ :=
  stable _ e (tagged j l)
def readTwo (j : Nat) (h : Proof Δ (condition z)) (l : Proof Δ (fix (snd z) a))
    (r : Proof Δ (fix (snd z) b))
    (e : Proof Δ (.eq (tr (split (.numeral j) x y) d) (SeedDenotation.tag j (SeedDenotation.pair a b)))) :
    action formulaP z d (split (.numeral j) x y) Δ :=
  readOne j h (paired l r) e

def cells (j : Fin 12) : Cell test j := by
  match j with
  | ⟨0,_⟩ =>
    exact cell 0 (readTwo 0 (ctx 0) (raw (ctx 0) _) (raw (ctx 0) _) (step0 _ _ _))
  | ⟨1,_⟩ =>
    exact cell 1 (readTwo 1 (ctx 1) (raw (ctx 1) _) (raw (ctx 1) _) (step1 _ _ _))
  | ⟨2,_⟩ =>
    exact cell 2 (readTwo 2 (ctx 2) (raw (ctx 2) _) (raw (ctx 2) _) (step2 _ _ _))
  | ⟨3,_⟩ =>
    exact cell 3 (readOne 3 (ctx 3) (raw (ctx 3) _) (step3 _ _))
  | ⟨4,_⟩ =>
    exact cell 4 (readOne 4 (ctx 4) (raw (ctx 4) _) (step4 _ _))
  | ⟨5,_⟩ =>
    exact cell 5 (readTwo 5 (ctx 5) (termRead (ctx 5) (Bounds.transport (Arity.row _ _) (sideAt 5).conjLeft)) (raw (ctx 5) _) (step5 _ _ _))
  | ⟨6,_⟩ =>
    have v := Bounds.splitAt (Arity.pair6 _ _) (sideAt 6).conjLeft
    exact cell 6 (readTwo 6 (ctx 6) (termRead (ctx 6) v.conjLeft) (termRead (ctx 6) v.conjRight) (step6 _ _ _))
  | ⟨7,_⟩ =>
    have v := Bounds.splitAt (Arity.pair7 _ _) (sideAt 7).conjLeft
    exact cell 7 (readTwo 7 (ctx 7) (termRead (ctx 7) v.conjLeft) (termRead (ctx 7) v.conjRight) (step7 _ _ _))
  | ⟨8,_⟩ =>
    exact cell 8 (readOne 8 (ctx 8) (pass (op := formulaP) (a := .var 2) (d := .var 1) (p₀ := .var 4) (sideAt 8).conjRight (ctx 8)) (step8 _ _))
  | ⟨9,_⟩ =>
    have v : Proof (scope 9) (.conj ((check formulaP).accepts (.var 0) (.var 1) (.var 2) (.var 4))
        ((check formulaP).accepts (.var 0) (.var 1) (.var 3) (.var 5))) := (sideAt 9).conjRight
    exact cell 9 (readTwo 9 (ctx 9) (pass v.conjLeft (ctx 9)) (pass v.conjRight (ctx 9)) (step9 _ _ _))
  | ⟨10,_⟩ =>
    exact cell 10 (readOne 10 (ctx 10) (pass (op := formulaP) (a := .var 2) (d := .var 1) (p₀ := .var 4) (sideAt 10).conjRight (ctx 10)) (step10 _ _))
  | ⟨11,_⟩ =>
    exact cell 11 (readOne 11 (ctx 11) (pass (op := formulaP) (a := .var 2) (d :=  .unary .succ (.var 1)) (p₀ := .var 4) (sideAt 11).conjRight (ctx 11)) (step11 _ _))
  | ⟨_+12,h⟩ => omega

def script : Arity.Script.Plan test := ⟨cells⟩
def read (u : Term n) (ok : Proof Δ (Arity.valid d a)) :
    Proof Δ (.eq (translate u a d) (tr a d)) := by
  let z := Travel.pair .zero u
  have c : Proof Δ (condition z) := pairFields.left _ _
  have e := (mapTwo .add c (.refl d)).eqTrans (zeroAdd _)
  have v := script.prove (m := z) (d := d) (Arity.widen e.symmEq ok)
  exact (mapTwo Substitution.raise (pairFields.right .zero u).symmEq (.refl _)).eqTrans
    (pass (op := formulaP) v c)

def closed (u : Term n) (ok : Proof Δ (Arity.valid d a)) :
    Proof Δ (.eq (translate .zero a d) (translate u a d)) :=
  (Walk.raisedZero _).eqTrans (read u ok).symmEq
end Forms

end Stable
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
