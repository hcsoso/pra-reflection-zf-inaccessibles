import TimeTravelZF.CertificateClosureRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Operand
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan (tagTerm joinCode)
open TreeScan.Library.Eval (atCode)
open TreeScan
open TreeScan.Library
open Path (component componentOk unary fromEnv)
open Path.ArithmeticRead (directValid)
open SourceProgram.Checked (quotedTerm quotedPair quotedOk normalized runOk)
open Script.Scan (needLive nonzeroTerm liveEq)
open ArityProgram (termArity)
open Bounds (inTerm)
open Translation (split)
open Walk (Action)
open Template (pairMove)
variable {f t u v z : Term n}

/-- A single scan proves evaluation and the depth-zero closure equation.
Both components refer to the same quoted operand and numerical environment. -/
def joint (a f y : Term n) := Assembly.conj (goal a f y) (Closure.conclusion a f)

theorem subConclusion {m : Nat} (σ : Fin n → Term m) :
    (Closure.conclusion a f).subst σ = Closure.conclusion (a.subst σ) (f.subst σ) := by
  simp only [Closure.conclusion,Closure.claim,Closure.closed,Closure.tagged,Closure.nil,
    atValue,TupleSyntax.bin,quotedTerm,SourceProgram.Checked.run,SourceProgram.Checked.args0,
    zeroCode,appCode,equals,cons,Term.subst_binary,Term.subst_one,Term.subst_zero,numberSubst]

def binMove (j : Nat) (l : Proof Δ (.eq a b)) (r : Proof Δ (.eq x y)) :
    Proof Δ (.eq (TupleSyntax.bin j a x) (TupleSyntax.bin j b y)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode l (mapTwo .nodeCode r (.refl _)))))

def closeMove (f : Term n) (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Closure.conclusion a f) (Closure.conclusion b f)) := by
  have t := SourceProgram.Checked.runMove (mapTwo SourceProgram.termP h (.refl .zero))
  exact pairMove 1 (binMove _ t (.refl _))
    (binMove _ (.refl _) (binMove _ t (.refl _)))

structure Scope (Δ : List (Formula n)) (w g f y : Term n) where
  ctx : Proof Δ (envOk w g)
  frame : Proof Δ (expression w f)
  tuple : Proof Δ (expression w y)

namespace Scope
variable (d : Scope Δ w g f y)

def combine (ok : Proof Δ (inTerm i a)) (l : Row Δ w g (goal a f y))
    (r : Row Δ w g (Closure.conclusion a f)) : Row Δ w g (joint a f y) :=
  ⟨_,pairRow d.ctx (goalOk d.frame d.tuple ok) (Closure.conclusionOk d.frame ok) l.check r.check⟩

def left (ok : Proof Δ (inTerm i a)) (h : Row Δ w g (joint a f y)) :
    Row Δ w g (goal a f y) :=
  ⟨_,leftRow d.ctx (goalOk d.frame d.tuple ok) h.check⟩

def right (ok : Proof Δ (inTerm i a)) (h : Row Δ w g (joint a f y)) :
    Row Δ w g (Closure.conclusion a f) :=
  ⟨_,rightRow d.ctx (Closure.conclusionOk d.frame ok) h.check⟩

def slot (ok : Proof Δ (inTerm i (cons .zero a))) (h : Row Δ w g (Matching.linksAt f y i)) :
    Row Δ w g (joint (cons .zero a) f y) :=
  d.combine ok (varRow d.ctx d.frame d.tuple ok h) (Closure.varRow d.ctx d.frame ok)

def literal (ok : Proof Δ (inTerm i (cons .one .zero))) : Row Δ w g (joint (cons .one .zero) f y) :=
  d.combine ok (zeroRow d.ctx d.frame ok y) (Closure.zeroRow d.ctx d.frame ok)

def successor (ok : Proof Δ (inTerm i (cons (.numeral 2) a))) (l : Row Δ w g (joint a f y)) :
    Row Δ w g (joint (cons (.numeral 2) a) f y) := by
  have child := Bounds.transport (Bounds.nextEq a) ok
  exact d.combine ok (succRow d.ctx d.frame d.tuple ok (d.left child l))
    (Closure.succRow d.ctx d.frame ok (d.right child l))

def add (ok : Proof Δ (inTerm i (split (.numeral 3) a b)))
    (l : Row Δ w g (joint a f y)) (r : Row Δ w g (joint b f y)) :
    Row Δ w g (joint (split (.numeral 3) a b) f y) := by
  have c := Bounds.splitAt (Bounds.plusEq a b) ok
  exact d.combine ok (Operand.addRow d.ctx d.frame d.tuple ok (d.left c.conjLeft l) (d.left c.conjRight r))
    (Closure.addRow d.ctx d.frame ok (d.right c.conjLeft l) (d.right c.conjRight r))

def mul (ok : Proof Δ (inTerm i (split (.numeral 4) a b)))
    (l : Row Δ w g (joint a f y)) (r : Row Δ w g (joint b f y)) :
    Row Δ w g (joint (split (.numeral 4) a b) f y) := by
  have c := Bounds.splitAt (Bounds.timesEq a b) ok
  exact d.combine ok (Operand.mulRow d.ctx d.frame d.tuple ok (d.left c.conjLeft l) (d.left c.conjRight r))
    (Closure.mulRow d.ctx d.frame ok (d.right c.conjLeft l) (d.right c.conjRight r))

end Scope

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode