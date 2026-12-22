import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainTerms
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
namespace Terms
open Report (ready both frame)
variable {lt : 4 < M}

open Bounds (inTerm)
variable {J : Formula 6}

structure Answer (lt : 4 < M) (v : Fin 9 → Term n) (d a : Term n) (Δ : List (Formula n)) where
  code : Term n
  checked : Proof Δ (status lt v d a code)

def issue (h : Result lt v₀ d a Δ) : Answer lt v₀ d a Δ := ⟨_,Report.write h⟩

def choose (t : Term n) (left : Answer lt v₀ d a (.eq t .zero :: Δ))
    (right : Answer lt v₀ d a (.eq t (.unary .succ (.unary .pred t)) :: Δ)) :
    Answer lt v₀ d a Δ := by
  refine ⟨.ternary .ifZero t left.code right.code,casesOf (zeroCases t) ?_ ?_⟩
  · exact Report.move (selectZero (a := t) (.logical (.premise .zero)) _ _) left.checked
  · exact Report.move (selectSucc (a := t) (i := .unary .pred t) (.logical (.premise .zero)) _ _) right.checked

def variableCase (lt : 4 < M) (lim : Slot.termPeak Rule.readOne < M) (h : Proof Δ (ready v₀))
    (bound : Proof Δ (Internal.lower (.binary .add (v₀ 0) d) (.unary .succ a))) :
    Answer lt v₀ d (cons .zero a) Δ := by
  let x := Term.binary .sub d a
  let y := Term.binary .sub a d
  let P := Formula.eq x .zero
  have p : Proof (P :: Δ) P := .logical (.premise .zero)
  refine choose x (choose y (issue (var lt _ ?_)) (issue (var lt _ ?_))) (issue (var lt _ ?_))
  · exact hitValues (Report.frame (PRA.under _ (PRA.under _ h))) lt lim _
      (PRA.under _ p) (.logical (.premise .zero))
  · have b := replaceBound (mapTwo .add h.conjLeft (.refl _)) (.refl _) bound
    exact farValues (Report.frame (PRA.under _ (PRA.under _ h))) lt
      (pairFields.left _ _) (pairFields.right _ _) (PRA.under _ (PRA.under _ b))
      (PRA.under _ p) (.logical (.premise .zero))
  · exact nearValues (Report.frame (PRA.under _ h)) lt _ (a := .unary .pred x) (.logical (.premise .zero))

def template (lt : 4 < M) (J : Formula 6) (a : Term 6) :=
  Answer lt (args (.var 0)) (.var 1) a [ready (args (.var 0)),J]

def certify {a : Term 6} (r : template lt J a) : Proof [] (clause J (check lt) a r.code) := by
  unfold clause
  rw [checkEq]
  exact .impIntro (.impIntro r.checked)

def env {J : Formula 6} :
    Proof [ready (args (.var (n := 6) 0)),J] (ready (args (.var 0))) := .logical (.premise .zero)
def side {J : Formula 6} : Proof [ready (args (.var 0)),J] J :=
  PRA.under _ (.logical (.premise .zero))

def room := SeedDescent.room (.var (n := 6) 0) (.var 1)
def varRule (lt : 4 < M) (lim : Slot.termPeak Rule.readOne < M) :
    template lt (Internal.lower room (.unary .succ (.var 2))) (cons .zero (.var 2)) :=
  variableCase lt lim env side

def literalRule (lt : 4 < M) : template lt (.eq (.var 2) .zero) (cons .one (.var 2)) :=
  issue (literal lt _ env side)

def nextRule (lt : 4 < M) :
    template lt (.conj (inTerm room (.var 2)) ((check lt).accepts (.var 0) (.var 1) (.var 2) (.var 4)))
      (cons (.numeral 2) (.var 2)) := by
  let j := Formula.conj (inTerm room (.var 2)) ((check lt).accepts (.var 0) (.var 1) (.var 2) (.var 4))
  have a := side (J := j)
  exact issue (succ env (pass a.conjRight env))

def binaryGuard (lt : 4 < M) := Formula.conj (inTerm room (.var 2)) (.conj (inTerm room (.var 3))
    (.conj ((check lt).accepts (.var 0) (.var 1) (.var 2) (.var 4))
      ((check lt).accepts (.var 0) (.var 1) (.var 3) (.var 5))))

def binRule (lt : 4 < M) (mul : Bool) :
    template lt (binaryGuard lt) (split (.numeral (Library.Partial.key mul)) (.var 2) (.var 3)) := by
  have a := (side (J := binaryGuard lt)).conjRight.conjRight
  exact issue (binary mul env (pass a.conjLeft env) (pass a.conjRight env))

def plan (lt : 4 < M) (lim : Slot.termPeak Rule.readOne < M) : Blueprint :=
  ⟨(varRule lt lim).code,(literalRule lt).code,(nextRule lt).code,
    (binRule lt false).code,(binRule lt true).code,.zero,.zero,.zero,.zero,.zero,.zero⟩

def unit : Check := ⟨.eq .zero .zero,.eq _ _⟩
def contract (lt : 4 < M) : Contract := ⟨check lt,unit,unit⟩

def casesProof (lt : 4 < M) (lim : Slot.termPeak Rule.readOne < M) : (contract lt).Cases (plan lt lim) :=
  ⟨certify (varRule lt lim),certify (literalRule lt),certify (nextRule lt),certify (binRule lt false),
    certify (binRule lt true),.impIntro (.refl _),.impIntro (.refl _),.impIntro (.refl _),
    .impIntro (.refl _),.impIntro (.refl _),.impIntro (.refl _)⟩
end Terms
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
