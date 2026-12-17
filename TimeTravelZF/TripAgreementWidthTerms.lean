import TimeTravelZF.TripAgreementWidthBridge

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler.Selection
open Lowering ZF.Bisimulation
open Source.Family (arg atom lhs rhs comparisonP rawLeft rawRight forwardCode reverseCode liftedReverse liftedForward reverseOpenCode)
open ObjectWalk.DiagonalRead (accepts)
open Witness (both implies)
local notation "C" => Source.Matrix.cons
variable {U V P Q G : Program 2} {xs : Fin 2 → Term n}

def Fit (Δ : List (Formula n)) (xs : Fin 2 → Term n) (d : Term n) (U : Program 2) :=
  Proof Δ (accepts d (.app U xs))
def OK (Δ : List (Formula n)) (xs : Fin 2 → Term n) (d : Term n) (P : Program 2) :=
  Proof Δ (rawValid (.app P xs) d)

def neg (h : Fit Δ xs d U) : Fit Δ xs d (fixed 8 U) :=
  recodeForm (fixedEq 8 (Proof.refl (.app U xs))) (ObjectWalk.DiagonalRead.deny h)

def conj (l : Fit Δ xs d U) (r : Fit Δ xs d V) : Fit Δ xs d (Witness.both U V) :=
  recodeForm (fixedEq 9 (binaryComp .pairCode U V xs (.refl _) (.refl _)))
    (ObjectWalk.DiagonalRead.join l r)

def imp (l : Fit Δ xs d U) (r : Fit Δ xs d V) : Fit Δ xs d (implies U V) :=
  neg (conj l (neg r))

def bind (h : Fit Δ xs (.unary .succ d) U) : Fit Δ xs d (fixed 10 U) :=
  recodeForm (fixedEq 10 (Proof.refl (.app U xs))) (Capped.closeBinder h)

def args (a b : Term n) : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)

def quote {o : Nat} (A : F) (h : A.obj ≤ o) (le : Proof Δ (Internal.lower d (.numeral o))) :
    Fit Δ (args a b) d (Source.Family.atom A).p :=
  recodeForm (Stock.formClosed A) (quotedForm A h le)

def argument {j m : Nat} (head : j ≤ m) (sc : Proof Δ (fitsAt k a))
    (room : Proof Δ (Internal.lower d (Raise.plus k m))) :
    Fit Δ (args a b) d (arg j (m+1)).p :=
  recodeForm (Transfer.arg j (m+1) sc
    (show Proof Δ (.eq (.app (.proj 0) (args a b)) a) from .equation (.proj 0 _)))
    (render (widen (Raise.scope (selectSlots head) .zero sc) room))

def weakenAt (G : Program 2) (ok : OK Δ xs d P) : OK Δ xs d (Source.weakenP P G) :=
  weaken (P := P) (xs := xs) (.refl _) G ok

def flipAt (G : Program 2) (fit : Fit Δ xs d U) (ok : OK Δ xs d P) :
    OK Δ xs d (Source.Matrix.flipP U G P) :=
  flip (P := U) (xs := xs) (B := P) (.refl _) G fit ok

def branchAt (G : Program 2) (l : Fit Δ xs d U) (r : Fit Δ xs d V)
    (left : OK Δ xs d P) (right : OK Δ xs d Q) :
    OK Δ xs d (Source.Clause.branch U V G P Q) :=
  Emit.split G l r left right

def direction (x : Fit Δ xs d U) (y : Fit Δ xs d V) (child : OK Δ xs d P) :
    OK Δ xs d (Witness.direction U V P) := by
  let A := Witness.both U (fixed 8 V)
  let g := Witness.branchCtx U V
  let h := C A g
  exact flipAt g (conj x (neg y)) (Emit.unpackAt U (fixed 8 V) h
    (weakenAt (C U (C (fixed 8 V) h)) child))

end Compiler.Selection
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
