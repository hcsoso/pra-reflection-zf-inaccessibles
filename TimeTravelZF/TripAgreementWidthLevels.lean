import TimeTravelZF.TripAgreementWidthRelation

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler.Replacement
open Lowering ZF.Bisimulation
open Source.Family (pairP uniqueP functionalP outputP hitP boundP filterP)
open Compiler.Selection (Fit OK conj imp neg bind quote flipAt weakenAt branchAt)
open Replace
local notation "C" => Source.Matrix.cons
variable {U V P Q G : Program 2} {xs : Fin 2 → Term n}

structure Level (Δ : List (Formula n)) (a k d : Term n) (m : Nat) where
  scope : Proof Δ (fitsAt k a)
  room : Proof Δ (Internal.lower d (Raise.plus k m))
  slots : Proof Δ (Internal.lower d (.numeral (m+2)))

variable {m i j : Nat}

def Level.next (h : Level Δ a k d m) : Level Δ a k (.unary .succ d) (m+1) :=
  ⟨h.scope,Selection.more h.room,incBound h.slots⟩

def Level.pair (h : Level Δ a k d m) (i j : Nat) (l : i ≤ m := by decide)
    (r : j ≤ m+1 := by decide) : Fit Δ (Replace.inputs a b) d (pairP i j (m+2)).p :=
  Selection.pairWidth l r h.scope h.room

def Level.fixed (h : Level Δ a k d m) (A : F) (fit : A.obj ≤ m+2 := by decide) :
    Fit Δ (Replace.inputs a b) d (Source.Family.atom A).p := quote A fit h.slots

def Level.live (h : Level Δ a k d m) (j : Nat) (lt : j+1 ≤ m+2 := by decide) :
    Proof Δ (Internal.lower d (.numeral (j+1))) :=
  extendBound h.slots (Raise.numeralLe _ _ lt)

def iffAt (l : Fit Δ xs d U) (r : Fit Δ xs d V) : Fit Δ xs d (Witness.equiv U V) :=
  conj (imp l r) (imp r l)

def allAt (h : Fit Δ xs (.unary .succ d) U) : Fit Δ xs d (fixed 8 (fixed 10 (fixed 8 U))) :=
  neg (bind (neg h))

def openAt {j : Nat} {op L R : Program 2} (i : Nat) (H : Program 2)
    (live : Proof Δ (Internal.lower d (.numeral (i+1)))) (fit : Fit Δ xs d U)
    (ok : OK Δ xs d (cellP j op (C (fixed 8 U) G) L R)) :
    OK Δ xs d (Source.Clause.openP H (constNat 2 i) G
      (cellP j op (C (fixed 8 U) G) L R)) := by
  have eq := (Match.Width.Clause.cellCtx (Δ := Δ) j op (C (fixed 8 U) G) L R xs).eqTrans
    (binaryComp .nodeCode _ G xs (fixedEq 8 (Proof.refl (.app U xs))) (.refl _))
  exact Emit.instanceAt H G (numeralEquation xs i) live eq fit ok

def readAt (i : Nat) (u g : Program 2) (live : Proof Δ (Internal.lower d (.numeral (i+1))))
    (fit : Fit Δ xs d V) (ok : OK Δ xs d P) : OK Δ xs d (readProgram i u V g P) := by
  let denied := C (fixed 8 (fixed 8 V)) g
  exact openAt (G := g) i (fixed 8 u) live (neg fit)
    (flipAt denied fit (weakenAt (C V denied) ok))

def saved (w : Saved) (sc : Scoped w.width 0 w.gamma)
    (le : Proof Δ (Internal.lower d (.numeral w.width))) :
    OK Δ (Replace.inputs a b) d w.address :=
  moveRaw (Stock.addressClosed w.tree.erase w.gamma).symmEq (.refl _)
    (loweredBook w.tree.erase w.gamma w.tree.checked sc le)

end Compiler.Replacement
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
