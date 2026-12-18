import TimeTravelZF.BoundaryMixedDispatch
import TimeTravelZF.BoundaryCommandDescent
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

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Mixed

namespace Refill

def sent (k : Nat) (policy : Program 3) (g i x : Term n) :=
  Formula.eq (action k policy g i) (original (issueReset (now k policy g i).board x))

def result (k : Nat) (policy : Program 3) (g i x : Term n) :=
  let j := Term.unary .succ i
  let src := now k policy g i
  let dst := now k policy g j
  let b := src.board
  Formula.conj (Inputs.passes (check k policy) j g)
    (.conj (active k policy g j)
      (History.descending k (header g) src dst (fst b) (parts b) (companions b) (controls b) x))

def fire (passed : Proof Δ (Inputs.passes (check k policy) i g))
    (act : Proof Δ (active k policy g i))
    (cmd : Proof Δ (sent k policy g i x))
    (allow : Proof Δ (Frame.mayPin k (now k policy g i).board x)) :
    Proof Δ (result k policy g i x) := by
  let src := now k policy g i
  let b := src.board
  let t := reg k policy g i
  have out := resetEq (Δ := Δ) x (Frame.unpack b)
  have down := Frame.descend (header g).budget src.log allow
  have ok : Proof Δ (enabled k policy g i) := originalOK (.refl t) cmd
    (resetOK (src := src) (cfg := header g) out (Frame.unpack b) down)
  have eq := (succEq (Δ := Δ) k policy g i).eqTrans
    ((originalEq (.refl t) cmd k (fst g)).eqTrans (updateEq _ _ _ _))
  have data := rightField (rightField out)
  have written := Generate.second eq (leftField out)
  have arg := rightField (rightField (rightField data))
  have ds := leftField (leftField data)
  have gr := rightField (leftField data)
  have ms := leftField (rightField data)
  have body := mapTwo .pairCode ds (mapTwo .pairCode gr (mapTwo .pairCode ms
    (mapTwo .pairCode (.refl (header g).budget) (mapOne .succ arg))))
  refine .conjIntro ((Inputs.yes (give ok)).eqTrans passed)
    (.conjIntro (.conjLeft (advanceSafe act ok)) (.conjIntro (Frame.unpack b) (.conjIntro down ?_)))
  apply decodeEq
  exact written.eqTrans (mapTwo .pairCode
    (mapTwo .pairCode (mapTwo .pairCode (.refl _) body) (.refl _))
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
      (mapTwo (game k).snoc (.refl _) (mapTwo .nodeCode (.refl _) arg))))))

def fireInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.imp (Inputs.passes (check k policy) (.var 1) (.var 2))
      (.imp (active k policy (.var 2) (.var 1))
        (.imp (sent k policy (.var 2) (.var 1) (.var 0))
          (.imp (Frame.mayPin k (now k policy (.var 2) (.var 1)).board (.var 0))
            (result k policy (.var 2) (.var 1) (.var 0))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact fire (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end Refill
end Mixed
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
