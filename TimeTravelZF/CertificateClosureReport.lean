import TimeTravelZF.CertificateClosureObserve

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

open TreeScan.Travel.Agreement.ProofTree.Depth
open Path.ArithmeticRead.Logic (Link less testLess lessOk rawLess normalizeLess)
open Compare (IffRows)

def report (z f : Term n) :=
  Pattern.form (fun _ => slots z f) (observed (.var 0) (.var 1))

def reportOk (hz : Proof Δ (expression w z)) (hf : Proof Δ (expression w f)) :
    Proof Δ (well w (report z f)) := by
  have v : ∀ j, Proof Δ (expression w (slots z f j)) :=
    fun j => Fin.cases hz (Fin.cases hf (fun l => Fin.elim0 l)) j
  exact Pattern.formProof (directValid v).valid (observed (.var 0) (.var 1))

def bothWays (x y : Term n) := Assembly.conj (arrow x y) (arrow y x)

def unpack (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (well w x)) (hy : Proof Δ (well w y))
    (h : Row Δ w g (bothWays x y)) : IffRows Δ w g x y :=
  ⟨⟨hx,hy,⟨_,leftRow ctx (arrowOk hx hy) h.check⟩⟩,
    ⟨hy,hx,⟨_,rightRow ctx (arrowOk hy hx) h.check⟩⟩⟩

def useLaw (ctx : Proof Δ (envOk w g))
    (ha : Proof Δ (well w a)) (hb : Proof Δ (well w b))
    (hx : Proof Δ (well w x)) (hy : Proof Δ (well w y))
    (e : Row Δ w g (arrow (Assembly.conj t (Assembly.conj a b)) (bothWays x y)))
    (ht : Proof Δ (well w t)) (q : Row Δ w g t) (l : Row Δ w g a) (r : Row Δ w g b) :
    IffRows Δ w g x y := by
  have data := pairRow ctx ht (andOk ha hb) q.check (pairRow ctx ha hb l.check r.check)
  have out := andOk (arrowOk hx hy) (arrowOk hy hx)
  exact unpack ctx hx hy ⟨_,applyRow ctx out e.check data⟩

def joined (a b : Term n) := TupleSyntax.bin (program .pairCode) a b
def taggedOk (j : Nat) (hz : Proof Δ (expression w z)) (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b)) :
    Proof Δ (well w (normalized j z (joined a b))) := by
  have v : ∀ i, Proof Δ (expression w (SourceProgram.Checked.tagSlots z zeroCode (joined a b) 0 i)) :=
    fun i => Fin.cases (literalOk _) (Fin.cases hz (Fin.cases (literalOk _)
      (fun _ => appTwo .pairCode ha hb))) i
  have h := Pattern.formProof (directValid v).valid (SourceProgram.Checked.tagOut j)
  exact h

end Closure

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode