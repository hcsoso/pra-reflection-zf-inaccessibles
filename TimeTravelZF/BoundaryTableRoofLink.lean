import TimeTravelZF.BoundaryTableRoofSafe
import TimeTravelZF.BoundaryTripleIssue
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

namespace Roofs

open Travel (size)

def tick (p i : Term n) := Term.binary .add (size p) i

def lastRoof (k : Nat) (N b p x a c : Term n) :=
  Formula.conj (.eq (size p) (.unary .succ a))
    (.conj (.eq (controls b) c)
      (.conj (.eq (level k b x) .zero)
        (Return.ordinary k b x (dot .zero .one a N (indices x)))))

def tip (k : Nat) (N p b i : Term n) :=
  lastRoof k N (Series.Dynamic.boardAt k N p b i) (Series.Dynamic.pagesAt k N p b i) (Series.Dynamic.point k b i) (tick p i) (controls b)

def latest (N f : Term n)
    (log : Proof Δ (.eq P (savedPage p b)))
    (out : Proof Δ (.eq B (Series.Dynamic.put k N p b f)))
    (pos : Proof Δ (.eq (width k b) x))
    (clock : Proof Δ (.eq (size p) a))
    (ctrl : Proof Δ (.eq (controls b) c)) :
    Proof Δ (lastRoof k N B P x a c) := by
  let edges := Term.binary (Machine.upperEdges k) b .zero
  have stamp := (mapOne Lists.size log).eqTrans ((Target.appendSize p b).eqTrans (mapOne .succ clock))
  have ctl := (controlEq (out.eqTrans (afterEq k N p b f .zero .one edges))).eqTrans ctrl
  have lev := (mapTwo (Machine.level k) out pos.symmEq).eqTrans (bornLevel k N p b f .zero .one edges)
  have data := mapTwo .pairCode (.refl .zero) (mapTwo .pairCode (.refl .one)
    (mapTwo .pairCode clock (mapTwo .pairCode (.refl N) (mapOne Lists.indices pos))))
  have cell := (mapTwo (Machine.ordinary k) out pos.symmEq).eqTrans
    ((born k N p b f .zero .one edges).eqTrans (mapOne .succ data))
  exact .conjIntro stamp (.conjIntro ctl (.conjIntro lev cell))

def firstTip (k : Nat) (N p b : Term n) : Proof Δ (tip k N p b .zero) :=
  latest N .zero (Series.Dynamic.initialPages _ _ _ _) (Series.Dynamic.initialBoard _ _ _ _)
    (addZero _).symmEq (addZero _).symmEq (.refl _)

def stepTip (ih : Proof Δ (tip k N p b i)) :
    Proof Δ (tip k N p b (.unary .succ i)) :=
  latest N .one (Series.Dynamic.nextPages _ _ _ _ _) (Series.Dynamic.nextBoard _ _ _ _ _)
    ((Proof.conjRight (Series.Dynamic.uniform k N p b i)).eqTrans (addSucc _ _).symmEq)
    ((Proof.conjLeft ih).eqTrans (addSucc _ _).symmEq) (.conjLeft (.conjRight ih))

theorem substTip {m : Nat} (σ : Fin n → Term m) (k : Nat) (N p b i : Term n) :
    (tip k N p b i).subst σ = tip k (N.subst σ) (p.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [tip,lastRoof,Series.Dynamic.point,tick,controls,level,width,Return.ordinary,dot,indices,size,
    Series.Dynamic.pagesAt,Series.Dynamic.boardAt,Series.Dynamic.output,Permanent.run,runBatch,Target.pair,Series.Dynamic.batchCode,
    fst,snd,tl,pair,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

def atTip (k : Nat) (N p b i : Term n) : Proof Δ (tip k N p b i) := by
  let A := tip k (rise N) (rise p) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,substTip,dropRise,Term.subst,Fin.cases_zero]
      exact firstTip _ _ _ _
    · simp only [A,atSuccessor,substTip,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (stepTip (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substTip,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def control (k : Nat) (N p b i : Term n) :
    Proof Δ (.eq (controls (Series.Dynamic.boardAt k N p b i)) (controls b)) :=
  .conjLeft (.conjRight (atTip _ _ _ _ _))

def spent (cfg : Header n) (k : Nat) (i : Term n)
    (ok : Proof Δ (nonzeroTerm (Frame.fuel src.board))) :
    Proof Δ (Launch.SourceBudget.spent src.board (write k cfg src i).board) := by
  let b := src.board
  have eq := (control (Δ := Δ) k cfg.budget src.log (debit b) i).eqTrans
    (controlEq (.refl (debit b)))
  exact .conjIntro ((Proof.impElim (zeroCases _) ok).eqTrans
    (mapOne .succ (leftField eq).symmEq)) (rightField eq)

def adjacent (k : Nat) (N p b i : Term n) :=
  let x := Series.Dynamic.point k b i
  let u := Series.Dynamic.boardAt k N p b i
  let z := width k u
  let a := tick p i
  let d := size (Series.Dynamic.pagesAt k N p b i)
  ChoiceBatch.linked k N (Series.Dynamic.pagesAt k N p b (.unary .succ i)) (Series.Dynamic.boardAt k N p b (.unary .succ i))
    x z u x .zero a d N (indices x) (indices z)

def link (k : Nat) (N p b i : Term n) : Proof Δ (adjacent k N p b i) := by
  let x := Series.Dynamic.point k b i
  let u := Series.Dynamic.boardAt k N p b i
  let q := Series.Dynamic.pagesAt k N p b i
  let z := width k u
  let edges := Term.binary (Machine.upperEdges k) u .zero
  have top := Proof.conjRight (Proof.conjRight (atTip (Δ := Δ) k N p b i))
  have wide := Proof.conjRight (Series.Dynamic.uniform (Δ := Δ) k N p b i)
  have hx : Proof Δ (inBoard k u x) := replaceBound wide.symmEq (.refl _) (withinSelf _)
  have hit := companion N q edges wide (Proof.conjLeft top)
  have mark := (mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl x) wide)).eqTrans hit
  have pivot := Proof.conjRight top
  have pairLink : ChoiceBatch.Link Δ k N (savedPage q u) (Series.Dynamic.put k N q u .one)
      x z u x .zero (tick p i) (size q) N (indices x) (indices z) :=
    ⟨mark, Return.old _ _ _ _ _ _ pivot, born k N q u .one .zero .one edges,
      Series.pageLast q u, pivot, Travel.Agreement.rangeSlot hx,
      Reserve.after _ _ _ _ _ _ hx, Return.selfAfter _ _ _ _ _ _ hx⟩
  exact (pairLink.change (Series.Dynamic.nextPages _ _ _ _ _) (Series.Dynamic.nextBoard _ _ _ _ _)).give

def adjacentInPRA (k : Nat) : Proof (n := 0) [] (.all (.all (.all (.all (adjacent k (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact link _ _ _ _ _

end Roofs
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
