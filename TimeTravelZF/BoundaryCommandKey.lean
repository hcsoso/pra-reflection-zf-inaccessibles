import TimeTravelZF.BoundaryCommandPayment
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

open Frame (inside fuel mayPin)

def keyCode : Program 3 := Inputs.Test.term (decode (.var 1)).key

def keyEq (i z g : Term n) :
    Proof Δ (.eq (.ternary keyCode i z g) (decode z).key) := by
  have eq : (decode (.var 1)).key.subst (triple i z g) = (decode z).key := by
    simp only [decode,fst,snd,Term.subst_unary,Term.subst]
    all_goals rfl
  rw [← eq]
  exact Inputs.Test.termEq (triple i z g) _

def firstPin {driver : Program 3} (old : Proof Δ (current k (compile k driver) g i))
    (free : Proof Δ (.eq (pointer (here k driver g i).board) .zero)) :
    Proof Δ (mayPin k (here k driver g i).board (.ternary keyCode i (regs k driver g i) g)) := by
  have data := Reserve.unpack (.conjRight old)
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ (keyEq _ _ _).symmEq) data.hj)
    (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ free))))

def firstStep (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (old : Proof Δ (current k (compile k (funded k P E keyCode fallback)) g i))
    (atPC : Proof Δ (.eq (read k P E keyCode fallback g i P)
      (code (witnessSite α υ depth nums child Γ))))
    (free : Proof Δ (.eq (pointer (frame k P E keyCode fallback g i)) .zero))
    (room : Proof Δ (Internal.lower (size (read k P E keyCode fallback g i E)) (.numeral depth)))
    (ok : Proof Δ (inside k (frame k P E keyCode fallback g i)
      (Env.get (read k P E keyCode fallback g i E) (.numeral α))
      (Env.get (read k P E keyCode fallback g i E) (.numeral υ)))) :
    let driver := funded k P E keyCode fallback
    Proof Δ (.conj (permitted k (compile k driver) g i)
      (current k (compile k driver) g (.unary .succ i))) :=
  fundedStep path old atPC (.conjIntro (.impIntro (PRA.under _ (firstPin old free)))
    (.impIntro (PRA.under _ (.conjIntro room ok))))

/-- On the first descent the reserve supplies a concrete in-range
position. The reset preserves the pending geometric request. -/
def retry {driver : Program 3}
    (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askReset (.ternary keyCode i (regs k driver g i) g))))
    (free : Proof Δ (.eq (pointer (here k driver g i).board) .zero))
    (ok : Proof Δ (inside k (here k driver g i).board x j)) :
    let later := (here k driver g (.unary .succ i)).board
    Proof Δ (.conj (Frame.afterReset k driver g i (.ternary keyCode i (regs k driver g i) g))
      (.conj (.eq (fuel later) (header g).budget)
        (.conj (.eq (pointer later) (.unary .succ (here k driver g i).key))
          (inside k later x j)))) := by
  have step := Frame.perform old cmd (firstPin old free)
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  have ctl := controlEq eq
  have hx := Proof.conjLeft (.conjRight ok)
  have len := (widthEq k _).eqTrans ((mapTwo .add (.refl _)
    (mapOne Lists.size (leftField eq))).eqTrans (widthEq _ _).symmEq)
  let now := here k driver g i
  let a := Term.ternary keyCode i (regs k driver g i) g
  have lvl : Proof Δ (.eq (level k (Frame.refilled (header g).budget now.board a) x)
      (level k now.board x)) := by
    apply Frame.levelOfPrefix hx
    intro Δ' dot hit
    have le := ordinaryBound hit
    exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans
      ((Return.readEq _ le).symmEq.eqTrans hit))
  have same := (mapTwo (Machine.level k) eq (.refl _)).eqTrans lvl
  exact .conjIntro step (.conjIntro (leftField ctl)
    (.conjIntro ((rightField ctl).eqTrans (mapOne .succ (keyEq _ _ _)))
      (.conjIntro (.conjLeft ok) (.conjIntro (replaceBound len.symmEq (.refl _) hx)
        (replaceBound (.refl _) same.symmEq (.conjRight (.conjRight ok)))))))

end Selector
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
