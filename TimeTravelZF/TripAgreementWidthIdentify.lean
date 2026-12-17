import TimeTravelZF.TripAgreementWidthLevels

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

open Source.Family (chosenCode seventhCode)

def joinWidth (h : Level Δ a k d 6) : OK Δ (Replace.inputs a b) d joinBook.address := by
  refine saved joinBook ?_ (h.live 4)
  intro A mem
  change A ∈ [sameAt 4 0,sameAt 1 0,(sameAt 4 1).neg] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide

def rawWidth (h : Level Δ a k d 5) : OK Δ (Replace.inputs a b) d rawBook.address := by
  refine saved rawBook ?_ h.slots
  intro A mem
  change A ∈ [F.mem 1 6,(belongsAt 1 6).neg] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> decide

def identify (h : Level Δ a k d 6) (i : Nat) (atSlot : i = 4 ∨ i = 1) (g : Program 2)
    (ok : OK Δ (Replace.inputs a b) d P) : OK Δ (Replace.inputs a b) d (identifyProgram i g P) := by
  have lt : i ≤ 7 := by omega
  let t := C (instanceBody i) g
  let u := C (deny (deny (equivalent i))) t
  have r : Fit Δ (Replace.inputs a b) d (equivalent i) :=
    h.fixed (sameAt i 0) (by rcases atSlot with rfl | rfl <;> decide)
  have l : Fit Δ (Replace.inputs a b) d (candidate i) := h.pair 2 i (by decide) lt
  exact readAt i lawBody g (h.live i (by omega)) (imp l r)
    (branchAt t l (neg r)
      (Emit.clash (candidate i) (C (deny (candidate i)) t) (Replace.inputs a b) d)
      (flipAt u r (weakenAt (C (equivalent i) u) ok)))

def coincideWidth (h : Level Δ a k d 5) : OK Δ (Replace.inputs a b) d coincideProgram := by
  exact Emit.witnessAt (choiceBody 2 8) chosenCode.p
    (Emit.unpackAt (candidate 0) (uniqueP 2 8).p distinguished
      (identify h.next 4 (by decide) uniquenessCtx
        (identify h.next 1 (by decide) oneCompared (weakenAt bothCompared (joinWidth h.next)))))

def functionalWidth (h : Level Δ a k d 5) (ok : OK Δ (Replace.inputs a b) d P) :
    OK Δ (Replace.inputs a b) d (functionalProgram P) := by
  have prem : Fit Δ (Replace.inputs a b) d premise := h.fixed (belongsAt 1 6)
  have un : Fit Δ (Replace.inputs a b) (.unary .succ d) (uniqueP 2 8).p :=
    allAt (imp (h.next.next.pair 3 0) (h.next.next.fixed (sameAt 0 1)))
  have choices : Fit Δ (Replace.inputs a b) d (choiceAt 2 8) := bind (conj (h.next.pair 2 0) un)
  exact readAt 1 original seventhCode.p (h.live 1) (imp prem choices)
    (branchAt given prem (neg choices) (weakenAt noMember (rawWidth h))
      (flipAt doubleChoice choices (weakenAt available ok)))

end Compiler.Replacement
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
