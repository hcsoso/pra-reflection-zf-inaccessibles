import TimeTravelZF.BoundaryLaunchRoot
import TimeTravelZF.ScheduleEquations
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

variable {dst : Row n}

def appended (k : Nat) (x y : Term n) :=
  Formula.eq (.binary (game k).snoc x (hd y)) y

def capture {act : Action} (e : Proof Δ (.eq y (addMove k t act a))) :
    Proof Δ (appended k t y) := by
  have node := e.eqTrans (snocEq _ _)
  have head := (mapOne .leftCode (mapOne .pred node)).eqTrans (headEq _ _)
  exact (mapTwo (game k).snoc (.refl _) head).eqTrans e.symmEq

def travelAppend
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (appended k src.tape dst.tape) :=
  capture (act := .travel) (k := k) (a := addr x y s r)
    (lastTape (src := returned k src x y s r a d v g dst.grade) (dst := dst) (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (ok))))))))))))))

def otherAppend
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (appended k src.tape dst.tape) := by
  refine casesOf ok ?_ (travelAppend (.logical (.premise .zero)))
  have hit : Proof (descending k cfg src dst d g m c j :: Δ)
      (descending k cfg src dst d g m c j) := .logical (.premise .zero)
  exact capture (k := k) (act := .descend) (a := j)
    (lastTape (dst := dst) (src := resetRow k cfg src d g m j) (.conjRight (.conjRight hit)))

def drawAppend
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (appended k src.tape dst.tape) :=
  capture (k := k) (act := .draw) (a := cell a .zero)
    (lastTape (dst := dst) (src := drawnRow k cfg src d g m r s a i f x)
      (.conjRight (.conjRight ok)))

def pairAppend (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (appended k src.tape dst.tape) :=
  capture (k := k) (act := .draw) (a := Series.batchAt a 2)
    (lastTape (dst := dst) (src := pairRow k cfg src d g m r s a) (.conjRight (.conjRight ok)))

def anyAppend (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (appended k src.tape dst.tape) :=
  casesOf ok (drawAppend (.logical (.premise .zero))) (pairAppend (.logical (.premise .zero)))

def captureStep
    (ok : Proof Δ (History.transition k cfg src dst x)) :
    Proof Δ (appended k src.tape dst.tape) :=
  casesOf ok (anyAppend (.logical (.premise .zero)))
    (otherAppend (.logical (.premise .zero)))


def direct (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (.eq (Generate.tape k policy g i) (decode (word k policy g i)).tape) := by
  let ys := args i g
  exact unaryComp .rightCode _ ys (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys
    (unaryComp .rightCode (stream k policy) ys (.refl _))))

def atNext (guard : Proof Δ (permitted k policy g i)) :
    Proof Δ (appended k (Generate.tape k policy g i) (Generate.tape k policy g (.unary .succ i))) := by
  have step := captureStep (generatedStep ((nextEq _ _ _ _).eqTrans (updateEq _ _ _ _)) guard)
  have eq := direct (Δ := Δ) k policy g (.unary .succ i)
  exact (mapTwo (game k).snoc (direct _ _ _ _) (mapOne .leftCode (mapOne .pred eq))).eqTrans
    (step.eqTrans eq.symmEq)

def firstMove (k : Nat) : Term n := cell Action.draw.tag (BankSeed.births k)

/-- At time zero emit the initial bank batch. At time one read the four-roof
batch from the seed. Each later time reads one more generated move. -/
def emit (k : Nat) (policy : Program 3) (g i : Term n) :=
  Term.ternary .ifZero i (firstMove k) (hd (Generate.tape k policy g (.unary .pred i)))

def schedule (k : Nat) (policy : Program 3) : Program 3 :=
  Inputs.Test.term (emit k policy (.var 1) (.var 2))

def emitEq (k : Nat) (policy : Program 3) (N g i : Term n) :
    Proof Δ (.eq (.ternary (schedule k policy) N g i) (emit k policy g i)) := by
  have e : (emit k policy (.var 1) (.var 2)).subst (triple N g i) = emit k policy g i := by
    simp only [emit,firstMove,Source.cell,Action.tag,BankSeed.births,Permanent.insert,batch,roof,hd,Generate.tape,Term.subst_ternary,Term.subst_binary,
      Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (triple N g i) _

def trace (k : Nat) (policy : Program 3) (N g i : Term n) :=
  historyTerm i N g (game k).snoc (schedule k policy)

def firstEq (k : Nat) (policy : Program 3) (N g : Term n) :
    Proof Δ (.eq (trace k policy N g (.unary .succ .zero)) (BankSeed.tape k)) := by
  have move := (emitEq (Δ := Δ) k policy N g .zero).eqTrans (zeroBranch _ _)
  exact (historyNext _ _ _ _ _).eqTrans (mapTwo (game k).snoc (historyBase _ _ _ _) move)

def further (k : Nat) (policy : Program 3) (N g i : Term n) :
    Proof Δ (.eq (trace k policy N g (amount i))
      (.binary (game k).snoc (trace k policy N g (.unary .succ i)) (hd (Generate.tape k policy g i)))) := by
  have move := (emitEq (Δ := Δ) k policy N g (.unary .succ i)).eqTrans
    ((succBranch _ _ _).eqTrans (mapOne .leftCode (mapOne .pred
      (mapTwo (tapeCode k policy) (predSucc _) (.refl g)))))
  exact (historyNext _ _ _ _ _).eqTrans (mapTwo (game k).snoc (.refl _) move)

def setup (policy : Program 3) (N : Term n) (prev : Proof Δ (.eq (prior g) (BankSeed.tape k))) :
    Proof Δ (.eq (trace k policy N g (amount .zero)) (Generate.tape k policy g .zero)) := by
  have row := decodeEq ((zeroEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _))
  have eq := (direct (Δ := Δ) k policy g .zero).eqTrans
    (lastTape (src := seedRow k g (prior g)) row)
  have seed := capture (k := k) (act := .draw) (t := prior g) (a := Series.batchAt (header g).height 4) eq
  exact (further k policy N g .zero).eqTrans ((mapTwo (game k).snoc
    ((firstEq _ _ _ _).eqTrans prev.symmEq) (.refl _)).eqTrans seed)

end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
