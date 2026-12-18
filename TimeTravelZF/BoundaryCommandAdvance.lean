import TimeTravelZF.BoundaryCommandRegion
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

namespace Selector
open TreeScan.Library (Site Reach advance paths)
open TreeScan.Library.Encode (code val)
open Theory.Compile.TowerReplay (start point atSite rules lookup locate)
variable {α υ depth nums : Nat} {child : Aux.Tree} {Γ : Aux.Ctx} {pc env : Term n}
variable {bs : List Bool} {P E fallback : Program 3}

open Frame (inside fuel)

def state (k : Nat) (P E fallback : Program 3) (g i : Term n) :=
  (here k (route k P E fallback) g i).board

def advanceAt (k : Nat) (P E fallback : Program 3) (g i x j : Term n) :=
  let b := state k P E fallback g i
  let t := state k P E fallback g (.unary .succ i)
  let y := width k b
  Formula.conj (.eq (fuel b) (.unary .succ (fuel t)))
    (.conj (.eq (pointer t) (pointer b))
      (.conj (.eq (width k t) (.unary .succ y))
        (.conj (between k t x y j)
          (.conj (inside k t x j) (inside k t y j)))))

def actualBetween (w : Proof Δ (.eq a y)) (ok : Proof Δ (between k t x a j)) :
    Proof Δ (between k t x y j) := by
  have e := w.symmEq
  exact .conjIntro ((mapTwo (Machine.roof k) (.refl _) e).eqTrans (.conjLeft ok))
    (.conjIntro ((mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) e)).eqTrans
      (.conjLeft (.conjRight ok)))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode e (.refl _))).eqTrans
        (.conjRight (.conjRight ok))))

def update (live : Proof Δ (nonzeroTerm (fuel (state k P E fallback g i))))
    (ok : Proof Δ (inside k (state k P E fallback g i) x j))
    (eq : Proof Δ (.eq (state k P E fallback g (.unary .succ i))
      (Frame.past k N p (state k P E fallback g i) j f e)))
    (edges : Proof Δ (between k (state k P E fallback g (.unary .succ i)) x
      (width k (debit (state k P E fallback g i))) j)) :
    Proof Δ (advanceAt k P E fallback g i x j) := by
  let b := state k P E fallback g i
  have ctl := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans
    (Frame.pastControls k N p b j f e)
  have amount := (Proof.impElim (zeroCases _) live).eqTrans (mapOne .succ (leftField ctl).symmEq)
  have len := (mapOne (Machine.width k) eq).eqTrans (Frame.pastWidth k N p b j f e)
  exact .conjIntro amount (.conjIntro (rightField ctl) (.conjIntro len
    (.conjIntro (actualBetween (Frame.debitWidth k b) edges)
      (.conjIntro (Frame.afterDrawAt eq ok) (Frame.freshAt eq (.conjLeft ok) (withinSelf j))))))

def successor (k : Nat) (P E fallback : Program 3) (g i : Term n) (α υ depth : Nat) (Γ : Aux.Ctx) :=
  let driver := route k P E fallback
  let b := state k P E fallback g i
  let y := width k b
  let x := boundAt k P E fallback g i α
  let j := boundAt k P E fallback g i υ
  let env := TreeScan.push y (objects k P E fallback g i)
  let pc := cursor k P E fallback g i
  Formula.conj (permitted k (compile k driver) g i)
    (.conj (current k (compile k driver) g (.unary .succ i))
      (.conj (advanceAt k P E fallback g i x j)
        (.conj (Internal.lower (size env) (.numeral (depth+1)))
          (.conj (Theory.Compile.TowerReplay.ready k (lhs pc)
            (val (Source.Quote.contextP (higherBody α υ :: Γ.map Aux.F.lift))) (size env))
            (.conj (.eq (Env.get env .zero) y)
              (.conj (.eq (Env.get env (.numeral (α+1))) x)
                (.eq (Env.get env (.numeral (υ+1))) j)))))))

/-- All geometric hypotheses concern the board before payment. Both
the input and the output remain eligible for the next local request. -/
def run (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (old : Proof Δ (current k (compile k (route k P E fallback)) g i))
    (atPC : Proof Δ (.eq (cursor k P E fallback g i) (code (witnessSite α υ depth nums child Γ))))
    (room : Proof Δ (Internal.lower (size (objects k P E fallback g i)) (.numeral depth)))
    (live : Proof Δ (nonzeroTerm (fuel (state k P E fallback g i))))
    (ok : Proof Δ (inside k (state k P E fallback g i) (boundAt k P E fallback g i α)
      (boundAt k P E fallback g i υ))) :
    Proof Δ (successor k P E fallback g i α υ depth Γ) := by
  let b := state k P E fallback g i
  let y := width k b
  let env := objects k P E fallback g i
  have paid := Frame.atDebit ok
  have res := execute path old atPC room (Frame.paid live) (.conjLeft paid)
    (.conjLeft (.conjRight paid)) (.conjRight (.conjRight paid))
  have step := Proof.conjLeft (.conjLeft res)
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  have edges := Proof.conjLeft (.conjRight (.conjLeft res))
  have next := update live ok eq edges
  have childReady := enterObject y path atPC room
  exact .conjIntro (.conjLeft step) (.conjIntro (.conjLeft (.conjRight step))
    (.conjIntro next (.conjIntro (.conjLeft childReady) (.conjIntro (.conjRight childReady)
      (.conjIntro (Env.first y env) (.conjIntro (Env.next y env _) (Env.next y env _)))))))

end Selector
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
