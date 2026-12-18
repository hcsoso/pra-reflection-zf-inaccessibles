import TimeTravelZF.BoundaryTripleGuards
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

variable {cfg : Header n} {src dst : Row n}

namespace Insertion

def options (k : Nat) (N p d g m c r t x : Term n) :=
  let b := chargedBody d g m c r
  let a := level k b x
  let ptr := width k b
  let mid := middle k N p b x
  let end₀ := last k N p b x a
  let tape := addMove k t .draw (batch x a)
  Formula.imp (.eq (resultAt k N t) (.unary .succ (Target.board p d g m (.unary .succ c) r)))
    (.imp (inBoard k b x)
    (.imp (Internal.lower (.numeral k) a)
    (.imp (nonzeroTerm N)
      (.conj (.eq (.binary (game k).legal N tape) .one)
      (.conj (.eq (.binary (game k).legal N (firstTape k tape ptr mid mid ptr)) .one)
        (.eq (.binary (game k).legal N (firstTape k tape mid end₀ end₀ mid)) .one))))))

def optionsProof (k : Nat) (N p d g m c r t x : Term n) :
    Proof Δ (options k N p d g m c r t x) := by
  let b := chargedBody d g m c r
  let a := level k b x
  let S := Formula.eq (resultAt k N t) (.unary .succ (Target.board p d g m (.unary .succ c) r))
  let Ξ := nonzeroTerm N :: Internal.lower (.numeral k) a :: inBoard k b x :: S :: Δ
  repeat apply Proof.impIntro
  have past : Proof Ξ S := .logical (.premise (.succ (.succ (.succ .zero))))
  have pos : Proof Ξ (inBoard k b x) := .logical (.premise (.succ (.succ .zero)))
  have hi : Proof Ξ (Internal.lower (.numeral k) a) := .logical (.premise (.succ .zero))
  have live : Proof Ξ (nonzeroTerm N) := .logical (.premise .zero)
  have out := legalDraw past pos hi
  have left := leftGuards p live (.refl (level k b x))
  have right := rightGuards p live (.refl (level k b x))
  exact .conjIntro (Permanent.legal out) (.conjIntro (Permanent.legal (Return.extend out left))
    (Permanent.legal (Return.extend out right)))

def optionsInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (options k
      (.var 8) (.var 7) (.var 6) (.var 5) (.var 4)
      (.var 3) (.var 2) (.var 1) (.var 0))))))))))) := by
  repeat apply Proof.allIntro
  exact optionsProof _ _ _ _ _ _ _ _ _ _

end Insertion
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
