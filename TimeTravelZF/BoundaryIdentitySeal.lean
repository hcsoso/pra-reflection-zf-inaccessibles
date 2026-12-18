import TimeTravelZF.BoundaryIdentityOpening
import TimeTravelZF.BoundaryRegularSealCheck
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

namespace Identity
open Travel.Agreement.ProofTree.Depth
variable {T U V M O W X Y Z I : Term n}

variable {D₀ F₀ G₀ L₀ P₀ : Term n} {check : Program 3}

/-- Follow the saved position through a roof history and then through
the current equality graph. The representative may have different
credit and a different private history. -/
def throughRoof (ok : Proof Δ (board k p b))
    (roof : Proof Δ (Return.ordinary k b T (dot l .one o c h)))
    (page : Proof Δ (Travel.slot p o W)) (output : Proof Δ (Travel.slot h V O))
    (same : Proof Δ (Return.same b O B)) :
    Proof Δ (agree k W V b B) := by
  have row := Picture.lookup (.conjRight ok) roof
  have saved := (mapTwo Lists.lookup (.refl p) (Reserve.stamp l o c h)).eqTrans page
  have pic := Picture.movePage (Inputs.value saved) (.conjRight row)
  have pos := Reserve.entry l o c output
  have path := Proof.conjRight (.conjRight (Picture.read pic (Grid.inside pos)))
  have edge := Proof.conjRight (.conjRight (Identity.read (.conjLeft ok) same))
  exact Ledger.transitive path (Ledger.transitive (Ledger.reflex _ (Inputs.value pos)) edge)

def openSeal (ok : Proof Δ (board k p b))
    (sealedAt : Proof Δ (Regularity.sealAt check k N p b Z B T l o c h M O W U V D₀ F₀ G₀ L₀ P₀))
    (live : Proof Δ (Return.ordinary k b B (dot j f t r s))) :
    Proof Δ (.conj (.eq D₀ j) (.conj (.eq .zero f)
      (.conj (.eq F₀ t) (Travel.slot L₀ t P₀)))) := by
  have domain := Proof.conjRight sealedAt
  have roof := Proof.conjRight (.conjRight (.conjRight domain))
  have page := Proof.conjRight roof
  have image := Proof.conjRight (.conjRight page)
  have sets := Proof.conjRight (.conjRight (.conjRight (.conjRight image)))
  have stored := Proof.conjRight (.conjRight sets)
  have record := Proof.conjRight (.conjRight stored)
  have path := throughRoof ok (.conjLeft roof) (.conjLeft page) (.conjLeft image) (.conjLeft sets)
  have ids := equalBirth (.conjLeft stored) (.conjLeft domain) (.conjLeft record) live path
  have tick := Proof.conjRight (.conjRight ids)
  exact .conjIntro (.conjLeft ids) (.conjIntro (.conjLeft (.conjRight ids))
    (.conjIntro tick ((mapTwo Lists.lookup (.refl _) tick.symmEq).eqTrans
      (.conjLeft (.conjRight record)))))

/-- The lookup follows from the checked prefix and the archived seal.
No current label match is demanded of the caller. -/
def liveLabel (ok : Proof Δ (state k (header g).archive (header g).base))
    (steps : Proof Δ (Inputs.passes (checkCode k policy) i g))
    (sealedAt : Proof Δ (Regularity.sealAt check k N (decode (word k policy g i)).log
      (decode (word k policy g i)).board Z B T l o c h M O W U V D₀ F₀ G₀ L₀ P₀))
    (live : Proof Δ (Return.ordinary k (decode (word k policy g i)).board B (dot j f t r s))) :
    Proof Δ (Travel.slot L₀ t P₀) :=
  .conjRight (.conjRight (.conjRight (openSeal (.conjLeft (checked ok steps)) sealedAt live)))

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
