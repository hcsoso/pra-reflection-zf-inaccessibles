import TimeTravelZF.BoundaryRegularAgreement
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

namespace Regularity
variable {driver : Program 3} {X Y Z I : Term n}

variable {T U V M O W D₀ F₀ G₀ L₀ P₀ R₀ : Term n} {check : Program 3}

/-- The page check depends only on the archived board, the two
positions there and the frozen formula data. The live board never
occurs in that check. -/
def stored (check : Program 3) (k : Nat) (N page U V D₀ F₀ G₀ L₀ P₀ : Term n) :=
  Formula.conj (inBoard k page U)
    (.conj (inBoard k page V)
      (.conj (mem (down page) (pair U V))
        (.conj (Return.ordinary k page V (dot D₀ .zero F₀ N G₀))
          (.conj (Travel.slot L₀ F₀ P₀)
            (.eq (.ternary check page (pair U V) (pair P₀ G₀)) .one)))))

/-- T is the supporting roof. M and O are its two history outputs.
The domain representative B need not be O. -/
def sealAt (check : Program 3) (k : Nat)
    (N log b Z B T l o c h M O page U V D₀ F₀ G₀ L₀ P₀ : Term n) :=
  Formula.conj (inBoard k b Z)
    (.conj (inBoard k b B)
    (.conj (mem (down b) (pair Z B))
    (.conj (inBoard k b T)
    (.conj (Return.ordinary k b T (dot l .one o c h))
    (.conj (Travel.slot log o page)
    (.conj (Travel.slot h U M)
    (.conj (Travel.slot h V O)
    (.conj (inBoard k b M)
    (.conj (inBoard k b O)
    (.conj (Return.same b M Z)
    (.conj (Return.same b O B)
      (stored check k N page U V D₀ F₀ G₀ L₀ P₀))))))))))))

def moveSeal (land : Landing Δ k u b (fields a d v r y) t)
    (logEq : Proof Δ (.eq S p)) (par : Parameter Δ k u b a v A B)
    (old : Proof Δ (sealAt check k N p b Z B T l o c h M O W U V D₀ F₀ G₀ L₀ P₀)) :
    Proof Δ (sealAt check k N S t (image k u Z) A (image k u T) l o
      (remaining c (fields a d v r y)) (translated k u h)
      (image k u M) (image k u O) W U V D₀ F₀ G₀ L₀ P₀) := by
  have hz := Proof.conjLeft old
  have edge := Proof.conjRight (.conjRight old)
  have roof := Proof.conjRight edge
  have record := Proof.conjRight roof
  have page := Proof.conjRight record
  have first := Proof.conjRight page
  have second := Proof.conjRight first
  have left := Proof.conjRight second
  have right := Proof.conjRight left
  have points := Proof.conjRight right
  have sets := Proof.conjRight points
  have copied := land.ordinary (Reserve.copy u (fields a d v r y) (.conjLeft record))
  refine .conjIntro (land.right hz) (.conjIntro (land.left par.archived)
    (.conjIntro (land.transferEdge par hz (.conjLeft edge))
      (.conjIntro (land.right (.conjLeft roof)) (.conjIntro copied ?_))))
  refine .conjIntro ((mapTwo Lists.lookup logEq (.refl _)).eqTrans (.conjLeft page))
    (.conjIntro (savedSlot k u (.conjLeft first)) (.conjIntro (savedSlot k u (.conjLeft second)) ?_))
  exact .conjIntro (land.right (.conjLeft left)) (.conjIntro (land.right (.conjLeft right))
    (.conjIntro (land.copySame (.conjLeft left) hz (.conjLeft points))
      (.conjIntro (land.transferSame par (.conjLeft right) (.conjLeft sets)) (.conjRight sets))))

end Regularity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
