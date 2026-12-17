import TimeTravelZF.TripAgreementWidthTerms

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

open Witness (rep rawMem memberCtx openedCtx negative claim readCtx)

def openCell {j : Nat} {op L R : Program 2} (H : Program 2)
    (live : Proof Δ (Internal.lower d .one)) (fit : Fit Δ (args a b) d U)
    (ok : OK Δ (args a b) d (cellP j op (C (fixed 8 U) G) L R)) :
    OK Δ (args a b) d (Source.Clause.openP H (constNat 2 0) G
      (cellP j op (C (fixed 8 U) G) L R)) := by
  let xs := args a b
  have eq := (lowerContext (Δ := Δ) (.binary (cellP j op (C (fixed 8 U) G) L R) a b)).eqTrans
    ((Stock.cellContextEq j op _ L R a b).eqTrans
      (binaryComp .nodeCode _ G xs (fixedEq 8 (Proof.refl (.app U xs))) (.refl _)))
  exact Emit.instanceAt H G (numeralEquation xs 0) live eq fit ok

def reject (i : Nat) (live : Proof Δ (Internal.lower d .one))
    (mem : Fit Δ (args a b) d (rawMem i)) (eq : Fit Δ (args a b) d rep) :
    OK Δ (args a b) d (Witness.reject i) := by
  let xs := args a b
  let t := openedCtx i
  let h := C (fixed 8 rep) (memberCtx i)
  exact openCell (G := memberCtx i) (Witness.body i) live (conj mem eq)
    (branchAt t mem eq
      (Emit.clash (rawMem i) (C (fixed 8 (rawMem i)) t) xs d)
      (keepAt h (C (fixed 8 rep) t) (Emit.clash rep h xs d)))

def take (i : Nat) (g h : Program 2) (ok : OK Δ xs (.unary .succ d) P) :
    OK Δ xs d (Witness.takeProgram i g h P) := by
  let A := Witness.both (Witness.point i) rep
  let B := C A h
  exact Emit.witnessAt A g (Emit.unpackAt (Witness.point i) rep B
    (weakenAt (Witness.selected i B) ok))

def readLaw (g : Program 2) (live : Proof Δ (Internal.lower d .one))
    (l : Fit Δ (args a b) d rawLeft.p) (r : Fit Δ (args a b) d rawRight.p)
    (ok : OK Δ (args a b) d P) : OK Δ (args a b) d (Witness.readProgram g P) := by
  have fit : Fit Δ (args a b) d claim := conj (imp l r) (imp r l)
  exact openCell (G := g) Witness.rawBody live (neg fit)
    (flipAt (Witness.readCtx g) fit (weakenAt (C claim (Witness.readCtx g))
      (Emit.unpackAt (rawLeft.imp rawRight).p (rawRight.imp rawLeft).p (C claim g) ok)))

end Compiler.Selection
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
