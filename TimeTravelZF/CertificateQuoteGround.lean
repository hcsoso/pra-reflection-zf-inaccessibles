import TimeTravelZF.CertificateQuoteRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


open Template (Row Ambient)
open Template.Standard (Admissible)
open Walk (Action)

structure Ground (Δ : List (Formula n)) (a : Term n) where
  valid : ∀ w, Proof Δ (expression w a)
  fixed : ∀ r : Action n, ∀ d, Proof Δ (.eq (r.term d a) a)

def nilGround : Ground Δ zeroCode :=
  ⟨Assembly.literalOk,Template.Root.fixedZero⟩

def Ground.binary (p : Program 2) (l : Ground Δ x) (r : Ground Δ y) :
    Ground Δ (combine (program p) x y) where
  valid w := appTwo p (l.valid w) (r.valid w)
  fixed op d := by
    have last := (op.link d y .zero).eqTrans (mapTwo .nodeCode (r.fixed op d) (op.empty d))
    exact Template.Root.app op _ _ ((op.link d x (cons y .zero)).eqTrans
      (mapTwo .nodeCode (l.fixed op d) last))

def runGround (h : Proof Δ (ok x)) : Ground Δ (run x) where
  valid w := runOk w h
  fixed op d := by
    have lit := Template.Root.fixedZero (Δ := Δ) op d
    have last := (op.link d zeroCode .zero).eqTrans (mapTwo .nodeCode lit (op.empty d))
    exact Template.Root.app op _ _ ((op.link d zeroCode (cons zeroCode .zero)).eqTrans
      (mapTwo .nodeCode lit last))

def valueGround (x : Term n) : Ground Δ (value x) := runGround (checkedOk raw x)

def Ground.admissible {m : Nat} {τ : Fin m → Term n} (h : ∀ i, Ground Δ (τ i)) (w : Term n) :
    Admissible Δ (fun _ => τ) w where
  valid d i := (h i).valid _
  stable := by
    constructor
    · intro d j le i
      exact (h i).fixed .shift _
    · intro d j le i t
      exact (h i).fixed (.inst t) _

def tagSlots (z x y : Term n) : Pattern.Slots n 4 :=
  fun _ => Fin.cases zeroCode (Fin.cases z (Fin.cases x (fun _ => y)))

def tagValid (hz : Ground Δ z) (hx : Ground Δ x) (hy : Ground Δ y) (w : Term n) :
    Admissible Δ (tagSlots z x y) w :=
  Ground.admissible (τ := tagSlots z x y 0)
    (Fin.cases nilGround (Fin.cases hz (Fin.cases hx (fun _ => hy)))) w

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked