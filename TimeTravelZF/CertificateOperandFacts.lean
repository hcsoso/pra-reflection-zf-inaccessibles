import TimeTravelZF.CertificateOperandAtoms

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

namespace Compare
open Bounds (inForm)
open Path.ArithmeticRead (Equality)
open Path.ArithmeticRead.Logic (Link openLink retarget equalLink lessLink less formMove lessAction)
open Path.ArithmeticRead.Logic.Machine (truth readTruth)
variable {h : Term n}

def eqFact (a b f : Term n) := equals (evaluated a f) (evaluated b f)
def ltFact (a b f : Term n) := less (evaluated a f) (evaluated b f)

def Input.sameRows (d : Input Δ w g i f y) (ok : Proof Δ (inForm i (same a b))) :
    IffRows Δ w g (eqFact a b f) (Path.ArithmeticRead.Logic.Machine.truth (same a b) y) := by
  have atom := Bounds.transport (Bounds.atomicArity _) ok
  have parts := Bounds.splitAt (Bounds.sameArity a b) atom
  let l := d.read parts.conjLeft
  let r := d.read parts.conjRight
  let both : IffRows Δ w g (eqFact a b f)
      (equals (projected a y) (projected b y)) :=
    ⟨equalLink d.ctx l r, equalLink d.ctx (reverse d.ctx l) (reverse d.ctx r)⟩
  exact both.cast (sameAt y ok)

def Input.smallerRows (d : Input Δ w g i f y) (ok : Proof Δ (inForm i (smaller a b))) :
    IffRows Δ w g (ltFact a b f) (Path.ArithmeticRead.Logic.Machine.truth (smaller a b) y) := by
  have atom := Bounds.transport (Bounds.atomicArity _) ok
  have parts := Bounds.splitAt (Bounds.lessArity a b) atom
  let l := d.read parts.conjLeft
  let r := d.read parts.conjRight
  let both : IffRows Δ w g (ltFact a b f)
      (less (projected a y) (projected b y)) :=
    ⟨lessLink d.ctx l r, lessLink d.ctx (reverse d.ctx l) (reverse d.ctx r)⟩
  exact both.cast (smallerAt y ok)

def IffRows.forward (ctx : Proof Δ (envOk w g)) (e : IffRows Δ w g x y)
    (h : Row Δ w g x) : Row Δ w g y :=
  ⟨_,applyRow ctx e.read.right e.read.proof.check h.check⟩

def IffRows.backward (ctx : Proof Δ (envOk w g)) (e : IffRows Δ w g x y)
    (h : Row Δ w g y) : Row Δ w g x :=
  ⟨_,applyRow ctx e.write.right e.write.proof.check h.check⟩

open Path.ArithmeticRead.Logic.Machine.Denied (Challenge)
variable {L : HistoryInduction.Language}

def data (c : Challenge Δ w g f y i a) : Input Δ w g i (Matching.numbers f) y :=
  ⟨c.ctx,Matching.numbersOk c.frame,c.tuple,c.matching⟩

def denySame (c : Challenge Δ w g f y i (same a b))
    (h : Row Δ w g (eqFact a b (Matching.numbers f))) :
    Template.HistoryRow L Δ w g bottom :=
  c.finish (((data c).sameRows c.scope).forward c.ctx h) L

def denySmaller (c : Challenge Δ w g f y i (smaller a b))
    (h : Row Δ w g (ltFact a b (Matching.numbers f))) :
    Template.HistoryRow L Δ w g bottom :=
  c.finish (((data c).smallerRows c.scope).forward c.ctx h) L

end Compare

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode