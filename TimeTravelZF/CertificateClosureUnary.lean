import TimeTravelZF.CertificateClosureLaws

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

namespace Closure
open TreeScan.Library.Partial (protectSlot zeroSlot)
open TreeScan.Library.Partial.Walk (code)
open TreeScan.Travel.Agreement.ProofTree.Depth.Truth (fact holds cmp)

open TupleSyntax (bin)
def nil : Term n := appCode .zero (.numeral (program (.zero 0))) .zero
def closed (x f : Term n) :=
  bin (program Partial.closeCode) x (bin (program .pairCode) nil f)
def tagged (x : Term n) := bin (program .nodeCode) nil x
def claim (x f : Term n) := equals (closed x f) (tagged (atValue x f))
def conclusion (a f : Term n) := claim (quotedTerm a) f

def nilOk (w : Term n) : Proof Δ (expression w nil) :=
  applicationOk (fixedSymbol (.zero 0)) (nilArgs w)

def claimOk (hx : Proof Δ (expression w x)) (hf : Proof Δ (expression w f)) :
    Proof Δ (well w (claim x f)) :=
  equalsOk (appTwo Partial.closeCode hx (appTwo .pairCode (nilOk w) hf))
    (appTwo .nodeCode (nilOk w) (appTwo numberValue hx hf))

def conclusionOk (hf : Proof Δ (expression w f)) (ok : Proof Δ (inTerm i a)) :
    Proof Δ (well w (conclusion a f)) := claimOk (quoteOk _ ok) hf

def three (x a f : Term n) := Matching.headArgs x a f
def threeOk (hx : Proof Δ (expression w x)) (ha : Proof Δ (expression w a))
    (hf : Proof Δ (expression w f)) : ∀ j, Proof Δ (expression w (three x a f j)) :=
  fun j => Fin.cases hx (Fin.cases ha (Fin.cases hf (fun k => Fin.elim0 k))) j

def varAt (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (ha : Proof Δ (expression w a)) (hf : Proof Δ (expression w f))
    (q : Row Δ w g (normalized 0 x a)) : Row Δ w g (claim x f) := by
  let v := directValid (threeOk hx ha hf)
  let r := Template.Standard.applyFixed v (fromEnv ctx) varLaw
  have out := claimOk hx hf
  exact ⟨_,applyRow ctx out r.check q.check⟩

def zeroAt (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (ha : Proof Δ (expression w a)) (hf : Proof Δ (expression w f))
    (q : Row Δ w g (normalized 1 x a)) : Row Δ w g (claim x f) := by
  let v := directValid (threeOk hx ha hf)
  let r := Template.Standard.applyFixed v (fromEnv ctx) zeroLaw
  have out := claimOk hx hf
  exact ⟨_,applyRow ctx out r.check q.check⟩

def succAt (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (ha : Proof Δ (expression w a)) (hf : Proof Δ (expression w f))
    (q : Row Δ w g (normalized 2 x a)) (l : Row Δ w g (claim a f)) : Row Δ w g (claim x f) := by
  let v := directValid (threeOk hx ha hf)
  let r := Template.Standard.applyFixed v (fromEnv ctx) succLaw
  have out := claimOk hx hf
  have mid := arrowOk (claimOk ha hf) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid r.check q.check) l.check⟩

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode