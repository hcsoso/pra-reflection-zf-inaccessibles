import TimeTravelZF.TripAgreementWidthLookup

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

open Source.Family (filterTestP imageTestP shiftTest issueCode thirdCode)

structure Sides (Δ : List (Formula n)) (xs : Fin 2 → Term n) (d : Term n) where
  left : Fit Δ xs d L
  mem : Fit Δ xs d M
  output : Fit Δ xs d O

def sidesAt (h : Level Δ a k d 2) : Sides Δ (Replace.inputs a b) d :=
  ⟨h.fixed (belongsAt 0 1),h.fixed (belongsAt 0 2),
    bind (conj (h.next.fixed (belongsAt 0 4)) (h.next.pair 0 1))⟩

def turnWidth (l : Fit Δ xs d U) (r : Fit Δ xs d V) (ok : OK Δ xs d P) :
    OK Δ xs d (turn U V P) :=
  flipAt (facing U V) (conj l (neg r)) (Emit.unpackAt U (deny V) (faced U V) ok)

def forwardWidth (h : Sides Δ xs d) : OK Δ xs d forwardTest := by
  have both := conj h.mem h.output
  exact turnWidth h.left h.output (branchAt (evidence L O) h.left (neg both)
    (Emit.clash L (C (deny L) (evidence L O)) xs d)
    (flipAt deniedPair both (Emit.unpackAt M O gotPair (Emit.clash O (C M (C O gotPair)) xs d))))

def reverseWidth (h : Sides Δ xs d) (ok : OK Δ xs d P) : OK Δ xs d (reverseTest P) :=
  turnWidth h.output h.left (branchAt (evidence O L) (conj h.mem h.output) (neg h.left)
    (branchAt Replace.missing h.mem h.output (weakenAt (C (deny M) Replace.missing) ok)
      (Emit.clash O (C (deny O) Replace.missing) xs d))
    (Emit.clash (deny L) (C (deny (deny L)) (evidence O L)) xs d))

def trim (h : Sides Δ xs d) (ok : OK Δ xs d P) : OK Δ xs d (trimTest P) :=
  Emit.unpackAt (Witness.implies L pairOut) (Witness.implies pairOut L) compared
    (branchAt Replace.sides (imp h.left h.output) (imp h.output h.left)
      (forwardWidth h) (reverseWidth h ok))

def compareWidth (h : Level Δ a k d 1) (ok : OK Δ (Replace.inputs a b) (.unary .succ d) P) :
    OK Δ (Replace.inputs a b) d (compareProgram P) := by
  have z := sidesAt (b := b) h.next
  have image : Fit Δ (Replace.inputs a b) (.unary .succ d) imageTestP.p := iffAt z.left z.output
  have filter : Fit Δ (Replace.inputs a b) (.unary .succ d) filterTestP.p :=
    iffAt z.left (conj z.mem z.output)
  exact flipAt thirdCode.p (bind (neg image))
    (weakenAt issueCtx (Emit.witnessAt imageTestP.neg.p issueCode.p
      (readAt 0 shiftTest.p raisedCtx (h.next.live 0) filter (trim z (weakenAt reduced ok)))))

end Compiler.Replacement
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
