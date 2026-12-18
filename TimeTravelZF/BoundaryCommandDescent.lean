import TimeTravelZF.BoundaryCommandAdvance
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Frame
variable {driver : Program 3}

def mayPin (k : Nat) (b x : Term n) :=
  Formula.conj (inBoard k b x)
    (.imp (nonzeroTerm (pointer b)) (mem (down b) (pair x (.unary .pred (pointer b)))))

def permit (N p : Term n) (ok : Proof Δ (mayPin k b x)) :
    Proof Δ (.eq (.ternary (Machine.permitted k) N (pair p b) x) .one) := by
  let xs := triple N (pair p b) x
  have st : Proof Δ (.eq (.app (.proj 1) xs) (pair p b)) := .equation (.proj 1 xs)
  have arg : Proof Δ (.eq (.app Machine.arg xs) x) := .equation (.proj 2 xs)
  have base := Target.right st
  have ds := unaryComp .leftCode _ xs base
  have rest := unaryComp .rightCode _ xs base
  have gr := unaryComp .leftCode _ xs rest
  have ctl := unaryComp .rightCode _ xs (unaryComp .rightCode _ xs rest)
  have ptr := unaryComp .rightCode _ xs ctl
  have w := (binaryComp .add _ _ xs (numeralEquation xs k)
    (unaryComp Lists.size _ xs ds)).eqTrans (widthEq k b).symmEq
  have diff := (binaryComp .sub _ _ xs w arg).eqTrans (.impElim (zeroCases _) (diffLive (.conjLeft ok)))
  have edge := binaryComp Lists.member _ _ xs (unaryComp .rightCode _ xs gr)
    (binaryComp .pairCode _ _ xs arg (unaryComp .pred _ xs ptr))
  refine takeSucc _ _ _ xs diff ?_
  refine Env.onList (pointer b) ?_ ?_
  · exact takeZero _ _ _ xs ((PRA.under _ ptr).eqTrans assumeEq) (numeralEquation xs 1)
  · have live : Proof (nonzeroTerm (pointer b) :: Δ) (nonzeroTerm (pointer b)) := .logical (.premise .zero)
    exact takeSucc _ _ _ xs ((PRA.under _ ptr).eqTrans (.impElim (zeroCases _) live))
      ((PRA.under _ edge).eqTrans (.impElim (PRA.under _ (.conjRight ok)) live))

def refilled (N b x : Term n) := chargedBody (fst b) (parts b) (companions b) N (.unary .succ x)

def descend (N p : Term n) (ok : Proof Δ (mayPin k b x)) :
    Proof Δ (.eq (.ternary (Machine.descendCode k) N (pair p b) x)
      (.unary .succ (pair p (refilled N b x)))) := by
  let xs := triple N (pair p b) x
  have st : Proof Δ (.eq (.app (.proj 1) xs) (pair p b)) := .equation (.proj 1 xs)
  have base := Target.right st
  have rest := unaryComp .rightCode _ xs base
  have ctl := binaryComp (Δ := Δ) .pairCode (.proj 0) _ xs (.equation (.proj 0 xs))
    (unaryComp .succ Machine.arg xs (.equation (.proj 2 xs)))
  have tail := binaryComp .pairCode _ _ xs
    (unaryComp .leftCode _ xs (unaryComp .rightCode _ xs rest)) ctl
  have board := binaryComp .pairCode _ _ xs (unaryComp .leftCode _ xs base)
    (binaryComp .pairCode _ _ xs (unaryComp .leftCode _ xs rest) tail)
  exact Orient.selectYes (p := Machine.permitted k) (permit N p ok)
    (unaryComp .succ Machine.reset xs (binaryComp .pairCode _ _ xs (Target.left st) board))

def afterReset (k : Nat) (driver : Program 3) (g i x : Term n) :=
  let now := here k driver g i
  let next := here k driver g (.unary .succ i)
  Formula.conj (permitted k (compile k driver) g i)
    (.conj (current k (compile k driver) g (.unary .succ i))
      (.conj (.eq next.tape (addMove k now.tape .descend x))
        (.conj (.eq next.log now.log)
          (.eq next.board (refilled (header g).budget now.board x)))))

def perform (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askReset x)))
    (ok : Proof Δ (mayPin k (here k driver g i).board x)) :
    Proof Δ (afterReset k driver g i x) := by
  let now := here k driver g i
  let next := here k driver g (.unary .succ i)
  have step := reset cmd (unpack now.board) (descend (header g).budget now.log ok)
  have out := (emitReset k cmd).eqTrans (resetEq x (unpack now.board))
  have eq := (nextEq (Δ := Δ) k (compile k driver) g i).eqTrans (updateEq _ _ _ _)
  have data := rightField (rightField out)
  have written := Generate.second eq (leftField out)
  have arg := rightField (rightField (rightField data))
  have tape := rightField (rightField (rightField (rightField written)))
  have row := leftField (leftField written)
  have ds := leftField (leftField data)
  have gr := rightField (leftField data)
  have ms := leftField (rightField data)
  have body := mapTwo .pairCode ds (mapTwo .pairCode gr (mapTwo .pairCode ms
    (mapTwo .pairCode (.refl (header g).budget) (mapOne .succ arg))))
  exact .conjIntro step (.conjIntro (nextCurrent old step)
    (.conjIntro (tape.eqTrans (mapTwo (game k).snoc (.refl _) (mapTwo .nodeCode (.refl _) arg)))
      (.conjIntro (leftField row) ((rightField row).eqTrans body))))

end Frame
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
