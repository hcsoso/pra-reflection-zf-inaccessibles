import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainPaired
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

structure Frame (Δ : List (Formula n)) (w g x u e l : Term n) where
  ctx : Proof Δ (envOk w g)
  hx : Proof Δ (expression w x)
  adm : Proof Δ (Uniform.admissible u e)
  hi : Proof Δ (Internal.lower u (.unary .succ l))
  hw : Proof Δ (.eq w (.unary .succ u))
  start : Row Δ w g (equals (Pattern.expr (fun _ : Fin 1 => x) (NumberSaved.start (.var 0)))
    (translate (.unary .succ l) (Arity.wrap 11 l (.binary AuxCode.base u e)) .one))
  read : Link Δ w g (Pattern.expr (fun _ : Fin 1 => x) Rule.readOne) (cons .zero (.unary .succ l))

def plug (f : Program 3) := Term.ternary f (.var (n := 1) 0) .zero .zero

theorem plugEq {f : Program 3} (e : T.code f = y) (x : Term n) :
    T.expr (fun _ : Fin 1 => x) (plug f) = applyAt y x := by
  subst y
  rfl

def applyMove (x : Term n) (eq : Proof Δ (.eq a b)) : Proof Δ (.eq (applyAt a x) (applyAt b x)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode eq (.refl _)))

def emitMove (eq : Proof Δ (.eq a b)) : Proof Δ (.eq (emit a) (emit b)) := by
  have m : Proof Δ (.eq (Leaf.emit a) (Leaf.emit b)) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (mapOne CompileTerm.compiler eq) (.refl _)))
  exact mapThree RootCode.guardP (mapTwo Symbol.valid m (.refl _)) m (.refl _)

def savedMove (hu : Proof Δ (.eq (fst μ) u)) (hl : Proof Δ (.eq (snd μ) l)) (d j : Term n) :
    Proof Δ (.eq (Paired.savedProgram μ d j)
      (emit (.binary getDefault (NumberSaved.saved u l (.var (n := 1) 0)) (.binary .sub j (.unary .succ d))))) :=
  emitMove (mapTwo _ (mapTwo _ (mapTwo .sub hu (mapOne .succ hl))
    (mapTwo _ (mapOne .succ hu) (mapTwo _ hl (.refl _)))) (.refl _))

def refOk (h : Frame Δ w g x u e l)
    (hj : Proof Δ (Internal.lower (.binary .sub u (.unary .succ l)) (.unary .succ j₀))) :
    Proof Δ (expression w (cons .zero (.unary .succ (.binary .add (.unary .succ l) j₀)))) :=
  moveExpr (.refl _) ((mapTwo Expression.valid (.refl _) h.hw).eqTrans
    (variableOk (incBound (fitOfGap (total h.hi hj)))))

def farRead (h : Frame Δ w g x u e l) (hu : Proof Δ (.eq (fst μ) u)) (hl : Proof Δ (.eq (snd μ) l))
    (hj : Proof Δ (Internal.lower (.binary .sub u (.unary .succ l))
      (.unary .succ (.binary .sub j₀ (.unary .succ d))))) :
    Link Δ w g (applyAt (Paired.savedProgram μ d j₀) x)
      (cons .zero (.unary .succ (.binary .add (.unary .succ l) (.binary .sub j₀ (.unary .succ d))))) := by
  have z : Proof Δ (expression w NumberSaved.Action.zeroArg) :=
    Pattern.exprProof _ (fun j => Fin.elim0 j) (.zero : Term 0)
  have ok : Proof Δ (expression w (applyAt (Paired.savedProgram μ d j₀) x)) :=
    applicationOk (RootCode.guardThreeOk _) (consArgs h.hx (consArgs z (consArgs z (nilArgs _))))
  exact ⟨ok,refOk h hj,(readBack h.ctx h.adm h.hi hj h.hx h.hw h.start).cast
    (pairMove 1 (applyMove x (savedMove hu hl d j₀)).symmEq (.refl _))⟩

def farValue (lt : 4 < M) (h : Frame Δ w g x u e l) (hu : Proof Δ (.eq (fst μ) u))
    (hl : Proof Δ (.eq (snd μ) l))
    (hj : Proof Δ (Internal.lower (.binary .sub u (.unary .succ l))
      (.unary .succ (.binary .sub j₀ (.unary .succ d))))) :
    Link Δ w g (applyAt ((Paired.port M (Paired.savedProgram μ d j₀) .zero).code
      (Fabric.scalar (Literal.numeral (plug (Slot.marker M))))) x)
      (uni Literal.program (cons .zero (.unary .succ (.binary .add (.unary .succ l)
        (.binary .sub j₀ (.unary .succ d)))))) := by
  let S := Paired.port M (Paired.savedProgram μ d j₀) .zero
  have ok : S.Good Δ := fun _ => RootCode.guardThreeOk _
  let p := scalar (T := S) (Nat.lt_trans (by decide) lt) (fun _ => rfl) ok h.ctx h.hx
    (Literal.numeral (plug (Slot.marker M)))
  have q : Link Δ w g (S.expr (fun _ : Fin 1 => x) (plug (Slot.marker M)))
      (cons .zero (.unary .succ (.binary .add (.unary .succ l) (.binary .sub j₀ (.unary .succ d))))) := by
    rw [plugEq (T := S) (f := Slot.marker M) S.replaceMarker]
    exact farRead h hu hl hj
  exact Quote.chain h.ctx p (outLiteral h.ctx lt q)
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
