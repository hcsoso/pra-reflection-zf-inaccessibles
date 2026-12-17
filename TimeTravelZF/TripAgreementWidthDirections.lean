import TimeTravelZF.TripAgreementWidthTransfer

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler.Selection
open Lowering ZF.Bisimulation
open Source.Family (arg atom lhs rhs comparisonP rawLeft rawRight forwardCode reverseCode liftedReverse liftedForward reverseOpenCode)
open ObjectWalk.DiagonalRead (accepts)
open Witness (both implies)
local notation "C" => Source.Matrix.cons
variable {U V P Q G : Program 2} {xs : Fin 2 → Term n}

open Witness (rawMem rep fPair fBody fNext fBase rBase rDenied rTest expanded)

structure TestWidth (Δ : List (Formula n)) (a b d : Term n) where
  live : Proof Δ (Internal.lower d .one)
  left : Fit Δ (args a b) d rawLeft.p
  mem : Fit Δ (args a b) d (rawMem 3)
  eq : Fit Δ (args a b) d rep
  zeroArg : Fit Δ (args a b) d (arg 0 4).p
  oneArg : Fit Δ (args a b) d (arg 1 4).p
  belongs : Fit Δ (args a b) d (Source.Family.atom (belongsAt 1 3)).p
  forward : ∀ G, OK Δ (args a b) d (Source.Schema.transfer 0 1 4 (.proj 0) G)
  reverse : ∀ G, OK Δ (args a b) d (Source.Schema.transfer 1 0 4 (.proj 0) G)

def tests (M : Mapped) (sc : Proof Δ (fitsAt k a))
    (room : Proof Δ (Internal.lower d (Raise.plus k 3)))
    (slots : Proof Δ (Internal.lower d (.numeral 4))) : TestWidth Δ a b d := by
  have two := extendBound slots (Raise.numeralLe 2 4 (by decide))
  exact ⟨extendBound slots (Raise.numeralLe 1 4 (by decide)),
    quote (.mem 0 2) (by decide) slots, quote (.mem 0 3) (by decide) slots,
    quote (sameAt 1 0) (by decide) slots, argument (by decide) sc room,
    argument (by decide) sc room, quote (belongsAt 1 3) (by decide) slots,
    fun G => transfer M G (.inr ⟨rfl,rfl⟩) sc room two,
    fun G => transfer M G (.inl ⟨rfl,rfl⟩) sc room two⟩

def forwardSplit (h : TestWidth Δ a b d) : OK Δ (args a b) d Witness.fSplit := by
  have test : OK Δ (args a b) d Witness.fTest :=
    branchAt fPair h.belongs h.oneArg
      (weakenAt (C (Witness.negative 3) fPair) (reject 3 h.live h.mem h.eq))
      (h.forward (C (arg 1 4).neg.p fPair))
  have r : Fit Δ (args a b) d rawRight.p := conj h.mem h.zeroArg
  exact branchAt (expanded fBase) h.left (neg r)
    (Emit.clash rawLeft.p (C rawLeft.neg.p (expanded fBase)) (args a b) d)
    (flipAt fNext r (Emit.unpackAt (rawMem 3) (arg 0 4).p fBody test))

def reverseSplit (h : TestWidth Δ a b d) : OK Δ (args a b) d Witness.rSplit :=
  branchAt (expanded rDenied) (conj h.mem h.zeroArg) (neg h.left)
    (branchAt rTest h.mem h.zeroArg
      (Emit.clash (rawMem 3) (C (fixed 8 (rawMem 3)) rTest) (args a b) d)
      (h.reverse (C (arg 0 4).neg.p rTest)))
    (Emit.clash rawLeft.neg.p (C rawLeft.neg.neg.p (expanded rDenied)) (args a b) d)

def forward (h : TestWidth Δ a b (.unary .succ d)) : OK Δ (args a b) d Witness.fProgram :=
  take 1 forwardCode.p liftedForward.p
    (readLaw fBase h.live h.left (conj h.mem h.zeroArg) (forwardSplit h))

def reverse (h : TestWidth Δ a b (.unary .succ d)) : OK Δ (args a b) d Witness.rProgram := by
  have cut : OK Δ (args a b) (.unary .succ d) Witness.rCut :=
    Emit.cutAt rBase h.left
      (weakenAt (C rawLeft.p rBase) (reject 2 h.live h.left h.eq))
      (readLaw rDenied h.live h.left (conj h.mem h.zeroArg) (reverseSplit h))
  let x := (Source.Family.atom (belongsAt 0 2)).p
  exact Emit.unpackAt x (arg 0 3).p reverseCode.p
    (weakenAt (C x (C (arg 0 3).p reverseCode.p)) (take 2 reverseOpenCode.p liftedReverse.p cut))

end Compiler.Selection
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
