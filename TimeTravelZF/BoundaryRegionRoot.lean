import TimeTravelZF.BoundaryRegionInduction
import TimeTravelZF.BoundaryLaunchRoot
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

namespace Region
open Travel.Agreement.ProofTree.Depth

namespace Archive
open Travel.Inputs.Archive
variable {dst : Row n}


open Launch

def seeded (k : Nat) (N : Term n) : Proof Δ (state k (BankSeed.log k N) (BankSeed.board k N)) :=
  planned (.unary .succ N) .one (roofs (.unary .succ N) .zero (initial k N) 2)
    (insertPlan (BankSeed.atW k N))

def rootState (k : Nat) (c a : Term n) :
    Proof Δ (state k (header (Launch.root k c a)).archive (header (Launch.root k c a)).base) := by
  have F := Launch.readRoot (Δ := Δ) k c a
  exact rewriteState F.log F.baseEq
    (replaceControls _ (rewriteState (.refl _) (Frame.unpack _).symmEq (seeded k (Launch.amount c))))

def reached (ok : Proof Δ (Inputs.passes (checkCode k policy) i (Launch.root k c a))) :
    Proof Δ (atRow k policy (Launch.root k c a) i) :=
  checked (rootState k c a) ok

def reachedInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.imp (Inputs.passes (checkCode k policy) (.var 0)
      (Launch.root k (.var 2) (.var 1))) (atRow k policy (Launch.root k (.var 2) (.var 1)) (.var 0)))))) :=
  .allIntro (.allIntro (.allIntro (.impIntro (reached (.logical (.premise .zero))))))

end Archive

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
