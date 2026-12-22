import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainVariable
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

namespace Report
def link (w g a b r : Term n) :=
  Formula.conj (expression w a) (.conj (expression w b) (Assembly.checked r w g (equals a b)))

theorem linkPlain (w g a b r : Term n) : QuantifierFree (link w g a b r) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))

theorem subLink (σ : Fin n → Term m) :
    (link w g a b r₁).subst σ = link (w.subst σ) (g.subst σ) (a.subst σ) (b.subst σ) (r₁.subst σ) := by
  simp only [link,expression,Assembly.checked,seq,equals,cons,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one]

def linkMove (e : Proof Δ (.eq r₁ r₂)) (h : Proof Δ (link w g a b r₂)) :
    Proof Δ (link w g a b r₁) :=
  .conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft
    ((mapOne (course Base.proofStep) e).eqTrans h.conjRight.conjRight))

def put (h : Link Δ w g a b) : Proof Δ (link w g a b h.row.code) :=
  .conjIntro h.left (.conjIntro h.right h.row.check)

def get (h : Proof Δ (link w g a b r₁)) : Link Δ w g a b :=
  ⟨h.conjLeft,h.conjRight.conjLeft,_,h.conjRight.conjRight⟩

def both (w g x p a b r : Term n) :=
  Formula.conj (.conj (symbolOk (.numeral 3) (fst p)) (symbolOk (.numeral 3) (snd p)))
    (.conj (link w g (applyAt (fst p) x) a (fst r))
      (link w g (applyAt (snd p) x) b (snd r)))

theorem plain (w g x p a b r : Term n) : QuantifierFree (both w g x p a b r) :=
  .conj (.conj (.eq _ _) (.eq _ _)) (.conj (linkPlain ..) (linkPlain ..))

theorem sub (σ : Fin n → Term m) :
    (both w g x p₀ a b r₁).subst σ =
      both (w.subst σ) (g.subst σ) (x.subst σ) (p₀.subst σ)
        (a.subst σ) (b.subst σ) (r₁.subst σ) := by
  simp only [both,subLink,symbolOk,subApp,Formula.subst,fst,snd,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Pattern.substNum]

def move (e : Proof Δ (.eq r₁ r₂)) (h : Proof Δ (both w g x p₀ a b r₂)) :
    Proof Δ (both w g x p₀ a b r₁) :=
  .conjIntro h.conjLeft (.conjIntro (linkMove (mapOne .leftCode e) h.conjRight.conjLeft)
    (linkMove (mapOne .rightCode e) h.conjRight.conjRight))

def read (h : Proof Δ (both w g x p₀ a b r₁)) : Duo Δ w g x p₀ a b :=
  ⟨⟨h.conjLeft.conjLeft,h.conjLeft.conjRight,h.conjLeft.conjLeft⟩,
    get h.conjRight.conjLeft,get h.conjRight.conjRight⟩

def code (h : Duo Δ w g x p₀ a b) := Travel.pair h.head.row.code h.body.row.code

def write (h : Duo Δ w g x p₀ a b) : Proof Δ (both w g x p₀ a b (code h)) :=
  .conjIntro (.conjIntro h.valid.head h.valid.body)
    (.conjIntro (linkMove (pairFields.left _ _) (put h.head))
      (linkMove (pairFields.right _ _) (put h.body)))

def fromNode (x : Term n) (t : Term 1) := Pattern.expr (fun _ : Fin 1 => x) t
theorem subFrom (σ : Fin n → Term m) :
    (fromNode x t).subst σ = fromNode (x.subst σ) t := Pattern.substExpr _ _ _

def startGoal (x u e l : Term n) := equals (fromNode x (NumberSaved.start (.var 0)))
  (translate (.unary .succ l) (Arity.wrap 11 l (.binary AuxCode.base u e)) .one)

def ready (v : Fin 9 → Term n) :=
  Formula.conj (.eq (v 0) (.binary .sub (v 4) (v 6)))
    (.conj (.conj (envOk (v 1) (v 2)) (expression (v 1) (v 3)))
      (.conj (.conj (Uniform.admissible (v 4) (v 5)) (Internal.lower (v 4) (.unary .succ (v 6))))
        (.conj (.eq (v 1) (.unary .succ (v 4)))
          (.conj (Assembly.checked (v 7) (v 1) (v 2) (startGoal (v 3) (v 4) (v 5) (v 6)))
            (link (v 1) (v 2) (fromNode (v 3) Rule.readOne)
              (cons .zero (.unary .succ (v 6))) (v 8))))))

theorem readyPlain (v : Fin 9 → Term n) : QuantifierFree (ready v) :=
  .conj (.eq _ _) (.conj (.conj (.eq _ _) (.eq _ _)) (.conj (.conj (.eq _ _) (.eq _ _))
    (.conj (.eq _ _) (.conj (.eq _ _) (linkPlain ..)))))

theorem subReady (σ : Fin n → Term m) :
    (ready v₀).subst σ = ready (fun i => (v₀ i).subst σ) := by
  simp only [ready,envOk,expression,Uniform.admissible,Internal.lower,Assembly.checked,seq,
    startGoal,equals,translate,Arity.wrap,subFrom,subLink,cons,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

def frame (h : Proof Δ (ready v₀)) :
    Frame Δ (v₀ 1) (v₀ 2) (v₀ 3) (v₀ 4) (v₀ 5) (v₀ 6) := by
  let a := h.conjRight
  let b := a.conjRight
  let c := b.conjRight
  exact ⟨a.conjLeft.conjLeft,a.conjLeft.conjRight,b.conjLeft.conjLeft,b.conjLeft.conjRight,
    c.conjLeft,⟨_,c.conjRight.conjLeft⟩,get c.conjRight.conjRight⟩

def vec (w g x u e l p q : Term n) : Fin 9 → Term n :=
  Fin.cases (.binary .sub u l) (NumberSaved.Action.Stage.vector w g x u e l p q)

def inputs (h : Frame Δ w g x u e l) := vec w g x u e l h.start.code h.read.row.code

def init (h : Frame Δ w g x u e l) : Proof Δ (ready (inputs h)) :=
  .conjIntro (.refl _) (.conjIntro (.conjIntro h.ctx h.hx) (.conjIntro (.conjIntro h.adm h.hi)
    (.conjIntro h.hw (.conjIntro h.start.check (put h.read)))))

def load (h : Frame Δ w g x u e l) : Proof Δ (ready (Vector.read (Vector.pack (inputs h)) 9)) := by
  have a := init h
  rw [← show (ready Term.var).subst (inputs h) = ready (inputs h) from subReady _] at a
  have r := Vector.Equal.formula (Vector.Equal.symm (Vector.unpack (inputs h))) (readyPlain _) a
  rw [subReady] at r
  exact r

end Report
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
