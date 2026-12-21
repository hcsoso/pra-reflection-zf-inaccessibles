import TimeTravelZF.CertificateOperandComparison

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

def reverseLaw : Proof (n := 2) [] (.imp (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 0))) :=
  .impIntro (Proof.symmEq (.logical (.premise .zero)))

def reverse (ctx : Proof Δ (envOk w g)) (e : Equality Δ w g x y) : Equality Δ w g y x := by
  have v : ∀ j, Proof Δ (expression w (slots x y j)) :=
    fun j => Fin.cases e.left (Fin.cases e.right (fun k => Fin.elim0 k)) j
  let r := Template.Standard.applyFixed (directValid v) (fromEnv ctx) reverseLaw
  exact ⟨e.right,e.left,⟨_,applyRow ctx (equalsOk e.right e.left) r.check e.proof.check⟩⟩

structure Input (Δ : List (Formula n)) (w g i f y : Term n) where
  ctx : Proof Δ (envOk w g)
  frame : Proof Δ (expression w f)
  tuple : Proof Δ (expression w y)
  links : Row Δ w g (Matching.linksAt f y i)

def Input.read (d : Input Δ w g i f y) (h : Proof Δ (inTerm i a)) :
    Equality Δ w g (evaluated a f) (projected a y) :=
  ⟨evaluatedOk d.frame h,projectOk d.tuple h,Compute.comparison d.ctx d.frame d.tuple h d.links⟩

def same (a b : Term n) := cons .zero (split .zero a b)
def smaller (a b : Term n) := cons .zero (split .one a b)

def sameAt (y : Term n) (ok : Proof Δ (inForm i (same a b))) :
    Proof Δ (.eq (Path.ArithmeticRead.Logic.Machine.truth (same a b) y) (equals (projected a y) (projected b y))) :=
  (readTruth y ok).eqTrans ((formMove _ _ (TupleSyntax.atomEq _ _)).eqTrans
    ((formMove _ _ (TupleSyntax.sameEq a b _)).eqTrans (Action.atom _ _ _ _)))

def smallerAt (y : Term n) (ok : Proof Δ (inForm i (smaller a b))) :
    Proof Δ (.eq (Path.ArithmeticRead.Logic.Machine.truth (smaller a b) y) (less (projected a y) (projected b y))) :=
  (readTruth y ok).eqTrans ((formMove _ _ (TupleSyntax.atomEq _ _)).eqTrans
    ((formMove _ _ (TupleSyntax.smallerEq a b _)).eqTrans (lessAction _ _ _ _)))

structure IffRows (Δ : List (Formula n)) (w g x y : Term n) where
  read : Link Δ w g x y
  write : Link Δ w g y x

def IffRows.cast (e : IffRows Δ w g x y) (h : Proof Δ (.eq t y)) : IffRows Δ w g x t :=
  ⟨openLink (retarget (.refl _) h e.read.accept),openLink (retarget h (.refl _) e.write.accept)⟩

end Compare

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode