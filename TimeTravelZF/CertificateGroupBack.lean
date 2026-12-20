import TimeTravelZF.CertificateGroupDown

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.GroupCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer
open TreeScan hiding enter ctx
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement
open Pattern (eval consEval)
open RootCut (four)
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)
open TupleCode (loop advance enter first rest firstEval restEval params save run runEval
  binaryEval call callEq predEval fourEval)
open EmbeddedCode (sameP sameValue matrixValue leastValue)
variable {m : Nat}
open TupleCode (ctx stack zeroEval packParams)
open Lowering
def ascend (x : Term n) :=
  let page := first (rest x)
  cons (operation Assemble.withTail (first page) (first (rest page)) (rest (rest page)) (first x)) (rest (rest x))
def back := Test.term (ascend (.var (n := 1) 0))

theorem ascendEval {ρ : Fin n → Nat} {x : Term n} {r : Nat} (i b g t : Term r) (s : Nat)
    (hx : eval ρ x = node (term t) (save (term i) (term b) (term g) s)) :
    eval ρ (ascend x) = node (term (Assemble.withTail i b g t)) s := by
  let page := first (rest x)
  have ep : eval ρ page = node (term i) (node (term b) (term g)) := by
    rw [show page = first (rest x) from rfl,firstEval,restEval,hx,save,sndNode,fstNode]
  have ei : eval ρ (first page) = term i := by rw [firstEval,ep,fstNode]
  have eb : eval ρ (first (rest page)) = term b := by rw [firstEval,restEval,ep,sndNode,fstNode]
  have eg : eval ρ (rest (rest page)) = term g := by rw [restEval,restEval,ep,sndNode,sndNode]
  have et : eval ρ (first x) = term t := by rw [firstEval,hx,fstNode]
  unfold ascend
  dsimp only
  rw [consEval,withTailEq ei eb eg et,restEval,restEval,hx,save,sndNode,sndNode]


theorem backEq (A : Signed.Formula) (g : Term (m+1)) (j s : Nat) :
    loop back j (node (term (Assemble.closeCore A m (z A m) (endCtx A j g))) (history A j g s)) =
      node (term (Assemble.close A (Reflection.variables m) (z A m) j g)) s := by
  induction j generalizing g s with
  | zero =>
    rw [Assemble.close,show (Reflection.variables m).length = m by simp [Reflection.variables]]
    rfl
  | succ j ih =>
    rw [TupleCode.advance,history,endCtx,ih,Assemble.close,
      show (Reflection.variables m).length = m by simp [Reflection.variables]]
    rw [back,callEq]
    exact ascendEval (Assemble.arg (Reflection.variables m) j) (parts A m j) g _ s rfl

end TimeTravelZF.Arithmetic.Certificate.GroupCode