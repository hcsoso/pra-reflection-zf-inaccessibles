import TimeTravelZF.BoundaryRowDraw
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

def ceiling (k : Nat) (b x W a : Term n) :=
  Formula.conj (inBoard k b W)
    (.conj (Return.ordinary k b W (pair .zero (pair .one a)))
      (mem (down b) (pair x W)))

def raiseOne (M p c : Term n) (old : Proof Δ (ceiling k b x W a)) :
    Proof Δ (ceiling k (put k M p b c x) (width k b) W a) := by
  have roof := Proof.conjLeft (Proof.conjRight old)
  exact .conjIntro (Reserve.after _ _ _ _ _ _ (.conjLeft old))
    (.conjIntro (Return.old _ _ _ _ _ _ roof)
      (underTop _ _ _ (.conjLeft old) (ordinaryRoof roof) (.conjRight (.conjRight old))))

def move (eq : Proof Δ (.eq v b)) (pt : Proof Δ (.eq y x))
    (old : Proof Δ (ceiling k b x W a)) : Proof Δ (ceiling k v y W a) :=
  .conjIntro (replaceBound (mapOne (Machine.width k) eq.symmEq) (.refl _) (.conjLeft old))
    (.conjIntro ((mapTwo (Machine.ordinary k) eq (.refl _)).eqTrans (.conjLeft (.conjRight old)))
      ((mapTwo Lists.member (mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq)))
        (mapTwo .pairCode pt (.refl _))).eqTrans (.conjRight (.conjRight old))))

def belowAt (k : Nat) (M p b x W a i : Term n) :=
  ceiling k (boardAt k M p b x i) (point k b i) W a

def beginBelow (M p : Term n) (hx : Proof Δ (inBoard k b x))
    (h : Proof Δ (ceiling k b x W a)) :
    Proof Δ (belowAt k M p b x W a .zero) :=
  move (rightField (readBack (firstOutput M p hx))) (addZero _) (raiseOne M p .zero h)

def stepBelow (ok : Proof Δ (stage k M p b x i))
    (h : Proof Δ (belowAt k M p b x W a i)) :
    Proof Δ (belowAt k M p b x W a (.unary .succ i)) :=
  move (rightField (readBack (nextOutput ok)))
    ((addSucc _ _).eqTrans (Proof.conjRight ok).symmEq)
    (raiseOne M (pagesAt k M p b x i) .one h)

def boundLaw (k : Nat) (M p b x W a i : Term n) :=
  Formula.imp (inBoard k b x)
    (.imp (ceiling k b x W a) (belowAt k M p b x W a i))

theorem substBound {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b x W a i : Term n) :
    (boundLaw k M p b x W a i).subst σ =
      boundLaw k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (W.subst σ)
        (a.subst σ) (i.subst σ) := by
  simp only [boundLaw,belowAt,ceiling,inBoard,Internal.lower,Return.ordinary,mem,down,
    boardAt,point,output,Permanent.run,runBatch,Target.pair,batchCode,width,pair,tl,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one,Term.subst_zero]

def boundStep (ih : Proof Δ (boundLaw k M p b x W a i)) :
    Proof Δ (boundLaw k M p b x W a (.unary .succ i)) := by
  let P := inBoard k b x
  let Q := ceiling k b x W a
  have hx : Proof (Q :: P :: Δ) P := .logical (.premise (.succ .zero))
  have prev := Proof.impElim (.impElim (PRA.under Q (PRA.under P ih)) hx)
    (.logical (.premise .zero))
  exact .impIntro (.impIntro (stepBelow (success M p i hx) prev))

def uniformBelow (k : Nat) (M p b x W a i : Term n) :
    Proof Δ (boundLaw k M p b x W a i) := by
  let A := boundLaw k (rise M) (rise p) (rise b) (rise x) (rise W) (rise a) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))) ?_ ?_
    · simp only [A,Formula.instantiate,substBound,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (beginBelow _ _ (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero))))
    · simp only [A,atSuccessor,substBound,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (boundStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substBound,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def bankBelow (M p i : Term n) (bank : Facts Δ k N b) :
    Proof Δ (belowAt k M p b (.numeral k) (.numeral (k+1))
      (pair .one (pair (.unary .succ N) (indices (.numeral (k+1))))) i) :=
  .impElim (.impElim (uniformBelow _ _ _ _ _ _ _ _) bank.hx)
    (.conjIntro bank.hw (.conjIntro bank.roof bank.first))

end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
