import TimeTravelZF.BoundaryRowLink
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

namespace Prefix
variable {P Q Y Z : Term n}

def indexChange (eq : Proof Δ (.eq j i))
    (old : Proof Δ (atStage k M p b x L i u v a t r q)) :
    Proof Δ (atStage k M p b x L j u v a t r q) := by
  have code := mapThree Zero.PR.insCode (mapOne .succ eq) (.refl x) (.refl (width k b))
  have run := mapTwo (Machine.batchFold k) code (.refl (pair M (pair p b)))
  have body := mapOne .rightCode (mapOne .pred run)
  exact transport (mapOne .leftCode body) (mapOne .rightCode body)
    (mapTwo build (mapOne .succ eq) (.refl L)) (.refl _) old

def suffix (k : Nat) (M p b x L i u v a t r q d : Term n) :=
  Formula.imp (inBoard k b x)
    (.imp (atStage k M p b x L i u v a t r q)
      (atStage k M p b x L (.binary .add i d) u v a t r q))

theorem substSuffix {m : Nat} (σ : Fin n → Term m) (k : Nat)
    (M p b x L i u v a t r q d : Term n) :
    (suffix k M p b x L i u v a t r q d).subst σ =
      suffix k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (L.subst σ)
        (i.subst σ) (u.subst σ) (v.subst σ) (a.subst σ) (t.subst σ) (r.subst σ)
        (q.subst σ) (d.subst σ) := by
  simp only [suffix,atStage,link,inBoard,Internal.lower,down,mem,Return.ordinary,Travel.slot,
    tags,table,pagesAt,boardAt,output,Permanent.run,runBatch,Target.pair,batchCode,width,pair,
    tl,fst,snd,Formula.subst,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_one]

def advance (ih : Proof Δ (suffix k M p b x L i u v a t r q d)) :
    Proof Δ (suffix k M p b x L i u v a t r q (.unary .succ d)) := by
  let A := inBoard k b x
  let B := atStage k M p b x L i u v a t r q
  have hx : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) hx)
    (.logical (.premise .zero))
  exact .impIntro (.impIntro (indexChange (addSucc i d) (keepNext hx old)))

def through (k : Nat) (M p b x L i u v a t r q d : Term n) :
    Proof Δ (suffix k M p b x L i u v a t r q d) := by
  let A := suffix k (rise M) (rise p) (rise b) (rise x) (rise L) (rise i)
    (rise u) (rise v) (rise a) (rise t) (rise r) (rise q) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp
      (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))
      (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))))))) ?_ ?_
    · simp only [A,Formula.instantiate,substSuffix,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (indexChange (addZero _) (.logical (.premise .zero))))
    · simp only [A,atSuccessor,substSuffix,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substSuffix,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim d all

def retain (hx : Proof Δ (inBoard k b x)) (le : Proof Δ (Internal.lower j i))
    (old : Proof Δ (atStage k M p b x L i u v a t r q)) :
    Proof Δ (atStage k M p b x L j u v a t r q) :=
  indexChange le.symmEq (.impElim (.impElim
    (through k M p b x L i u v a t r q (.binary .sub j i)) hx) old)

end Prefix
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
