import TimeTravelZF.BoundaryRowCut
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

def appendLabel : Program 3 :=
  Lists.append.apply₂ (.proj 1) (nodeCode.apply₂
    (nodeCode.apply₂ (constNat 3 3) (.proj 0)) (constNat 3 0))

def build : Program 2 := .recNat (.proj 0) appendLabel

def table (L i : Term n) := Term.binary build i L
def tags (L i : Term n) := table L (.unary .succ i)

def empty (L : Term n) : Proof Δ (.eq (table L .zero) L) := by
  let xs : Fin 1 → Term n := Fin.cases L Fin.elim0
  exact (Proof.equation (.recZero (.proj 0) appendLabel xs)).eqTrans (.equation (.proj 0 xs))

def append (L i : Term n) :
    Proof Δ (.eq (tags L i) (savedPage (table L i) (label i))) := by
  let xs : Fin 1 → Term n := Fin.cases L Fin.elim0
  let ys : Fin 3 → Term n := Fin.cases i (Fin.cases (table L i) xs)
  have tag := binaryComp .nodeCode _ (.proj 0) ys (numeralEquation (Δ := Δ) ys 3)
    (.equation (.proj 0 ys))
  exact (Proof.equation (.recSucc (.proj 0) appendLabel xs i)).eqTrans
    (binaryComp Lists.append (.proj 1) _ ys (.equation (.proj 1 ys))
      (binaryComp .nodeCode _ _ ys tag (numeralEquation ys 0)))

def first (L : Term n) :
    Proof Δ (.eq (tags L .zero) (savedPage L (label .zero))) :=
  (append L .zero).eqTrans (mapTwo Lists.append (empty L) (.refl _))

def alignChange (lab : Proof Δ (.eq Y L)) (log : Proof Δ (.eq Q p))
    (ok : Proof Δ (aligned L p)) : Proof Δ (aligned Y Q) :=
  .conjIntro ((mapOne Lists.size log).eqTrans
    ((Proof.conjLeft ok).eqTrans (mapOne Lists.size lab).symmEq))
    ((mapTwo Lists.lookup lab (.refl _)).eqTrans (.conjRight ok))

def matchLaw (k : Nat) (M p b x L i : Term n) :=
  Formula.imp (inBoard k b x) (.imp (aligned L p)
    (aligned (tags L i) (pagesAt k M p b x i)))

theorem substMatch {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b x L i : Term n) :
    (matchLaw k M p b x L i).subst σ =
      matchLaw k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (L.subst σ)
        (i.subst σ) := by
  simp only [matchLaw,inBoard,Internal.lower,aligned,Travel.slot,tags,table,size,pagesAt,
    output,Permanent.run,runBatch,Target.pair,batchCode,width,pair,tl,fst,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,two,
    Travel.Agreement.ProofTree.Depth.Ledger.bank,tagTerm,Term.subst_zero,Term.numeral]

def matchStart (k : Nat) (M p b x L : Term n) :
    Proof Δ (matchLaw k M p b x L .zero) := by
  have hx : Proof (aligned L p :: inBoard k b x :: Δ) (inBoard k b x) :=
    .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (alignChange (first L)
    (leftField (readBack (firstOutput M p hx)))
    (BankSeed.push (.logical (.premise .zero)) _ _)))

def matchStep (ih : Proof Δ (matchLaw k M p b x L i)) :
    Proof Δ (matchLaw k M p b x L (.unary .succ i)) := by
  let A := inBoard k b x
  let B := aligned L p
  have hx : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have ok := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) hx)
    (.logical (.premise .zero))
  exact .impIntro (.impIntro (alignChange (append L _)
    (leftField (readBack (nextOutput (success M p i hx)))) (BankSeed.push ok _ _)))

def matchAll (k : Nat) (M p b x L i : Term n) :
    Proof Δ (matchLaw k M p b x L i) := by
  let A := matchLaw k (rise M) (rise p) (rise b) (rise x) (rise L) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.conj (.eq _ _) (.eq _ _))
      (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,substMatch,dropRise,Term.subst,Fin.cases_zero]
      exact matchStart _ _ _ _ _ _
    · simp only [A,atSuccessor,substMatch,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (matchStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substMatch,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def matchesAt (M i : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    Proof Δ (aligned (tags L i) (pagesAt k M p b x i)) :=
  .impElim (.impElim (matchAll _ _ _ _ _ _ _) hx) al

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
