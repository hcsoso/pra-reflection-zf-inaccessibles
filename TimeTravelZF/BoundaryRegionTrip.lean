import TimeTravelZF.BoundaryRegionMarkCopy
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


def safe (k : Nat) (b : Term n) := Formula.conj (board k b) (Marks.state k b)

def initialSafe (k : Nat) (N : Term n) : Proof Δ (safe k (opening k N)) :=
  .conjIntro (initial k N) (Marks.initial k N)

def draw (N p c : Term n) (ok : Proof Δ (Identity.coherent k b)) (old : Proof Δ (safe k b))
    (h : Proof Δ (.eq (.binary (Machine.plan k) b a) (.unary .succ (tag i f e)))) :
    Proof Δ (safe k (afterBirth k N p b c (tag i f e))) :=
  .conjIntro (execute N p c ok (.conjLeft old) h) (Marks.birth N p c i f e (.conjRight old))

def travel (old : Proof Δ (safe k b)) (page : Proof Δ (safe k u))
    (mark : Proof Δ (mem (companions b) (pair x z)))
    (ok : Proof Δ (Identity.coherent k (output k u b (fields a d v j z)))) :
    Proof Δ (safe k (output k u b (fields a d v j z))) := by
  let q := fields a d v j z
  have hz := Marks.target (Proof.conjRight old) mark
  have both := bothPages q (Proof.conjLeft page) (Proof.conjLeft old)
  have edges := change (arrowsEq k u b q) (append both (bridgesValid a d v j u hz))
  have dots : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (fst (output k u b q)) (fst (joined k u b q))) :=
    (boardDots k u b q).eqTrans (leftField (joinEq k u b q)).symmEq
  exact .conjIntro (close (diagramEq _ _ _ _) dots ok edges)
    (Marks.merge q (.conjRight page) (.conjRight old))

def trip (guard : Return.Guards Δ k N p b x z s j a d u v w)
    (identity : Proof Δ (Identity.state k p b)) (old : Proof Δ (safe k b)) (page : Proof Δ (safe k u)) :
    Proof Δ (safe k (output k u b (fields a d v j z))) :=
  travel old page guard.companion (Identity.tripCoherent guard identity)

def travelLaw (k : Nat) (b u x z a d v j : Term n) :=
  let dst := output k u b (fields a d v j z)
  Formula.imp (safe k b) (.imp (safe k u) (.imp (mem (companions b) (pair x z))
    (.imp (Identity.coherent k dst) (safe k dst))))

def travelInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (travelLaw k
      (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))) := by
  repeat apply Proof.allIntro
  unfold travelLaw
  dsimp only
  repeat apply Proof.impIntro
  exact travel (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
