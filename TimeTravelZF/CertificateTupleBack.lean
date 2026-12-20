import TimeTravelZF.CertificateTupleDown

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.TupleCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open TreeScan.Travel.Inputs TreeScan.Travel.Agreement
open Pattern (eval consEval)
open RootCut (four)
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Script.Counter (matrixCode block bindRev omegaCode)

def ascend (x : Term n) :=
  let page := first (rest x)
  cons (combine (first page) (first (rest page)) (rest (rest page)) (first x)) (rest (rest x))
def back := Test.term (ascend (.var (n := 1) 0))

theorem ascendEval {ρ : Fin n → Nat} {x : Term n} {r : Nat} (i b g t : Term r) (s : Nat)
    (hx : eval ρ x = node (term t) (save (term i) (term b) (term g) s)) :
    eval ρ (ascend x) = node (term (Tuple.bind i b g t)) s := by
  let page := first (rest x)
  have ep : eval ρ page = node (term i) (node (term b) (term g)) := by
    rw [show page = first (rest x) from rfl,firstEval,restEval,hx,save,sndNode,fstNode]
  have ei : eval ρ (first page) = term i := by rw [firstEval,ep,fstNode]
  have eb : eval ρ (first (rest page)) = term b := by rw [firstEval,restEval,ep,sndNode,fstNode]
  have eg : eval ρ (rest (rest page)) = term g := by rw [restEval,restEval,ep,sndNode,sndNode]
  have et : eval ρ (first x) = term t := by rw [firstEval,hx,fstNode]
  unfold ascend
  dsimp only
  rw [consEval,combineEval ei eb eg et,restEval,restEval,hx,save,sndNode,sndNode]

theorem backEq (a t : Term n) (xs : List (Term n)) (g : Term n) (s : Nat) :
    loop back xs.length (node (term t) (history a xs g s)) =
      node (term (Tuple.peel a t xs g)) s := by
  induction xs generalizing g s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.length_cons,advance,history,ih,Tuple.peel]
    rw [back,callEq]
    exact ascendEval i (bindRev a xs) g _ s rfl

end TimeTravelZF.Arithmetic.Certificate.TupleCode