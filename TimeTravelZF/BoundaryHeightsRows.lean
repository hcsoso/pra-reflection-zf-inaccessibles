import TimeTravelZF.BoundaryHeightsMoves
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

namespace Capped
open Travel.Inputs.Archive
open Region
variable {dst : Row n} {P Q : Term n}

def rowLaw (k : Nat) (M p b x i : Term n) :=
  Formula.imp (inBoard k b x) (.imp (Heights.state k p b)
    (Heights.state k (pagesAt k M p b x i) (boardAt k M p b x i)))

theorem stateSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (p b : Term n) :
    (Heights.state k p b).subst σ = Heights.state k (p.subst σ) (b.subst σ) := by
  simp only [Heights.state,Heights.board,Heights.rows,Heights.archive,Entries.allAt,Inputs.passes,
    Inputs.bad,size,pair,fst,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

theorem substRow {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b x i : Term n) :
    (rowLaw k M p b x i).subst σ =
      rowLaw k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (i.subst σ) := by
  simp only [rowLaw,stateSubst,inBoard,Internal.lower,pagesAt,boardAt,output,Permanent.run,
    runBatch,Target.pair,batchCode,width,pair,tl,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_ternary,Term.subst_unary]

def rowFirst (k : Nat) (M p b x : Term n) :
    Proof Δ (rowLaw k M p b x .zero) := by
  have hx : Proof (Heights.state k p b :: inBoard k b x :: Δ) (inBoard k b x) :=
    .logical (.premise (.succ .zero))
  have eq := readBack (firstOutput M p hx)
  have pre : Proof (Heights.state k p b :: inBoard k b x :: Δ) (Heights.state k p b) := .logical (.premise .zero)
  exact .impIntro (.impIntro (Heights.rewriteState (leftField eq) (rightField eq)
    (Heights.birth _ _ _ _ pre (Heights.boundAt (.conjLeft pre) hx))))

def rowStep (ih : Proof Δ (rowLaw k M p b x i)) :
    Proof Δ (rowLaw k M p b x (.unary .succ i)) := by
  let A := inBoard k b x
  let B := Heights.state k p b
  have hx : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) hx)
    (.logical (.premise .zero))
  have eq := readBack (nextOutput (success M p i hx))
  exact .impIntro (.impIntro (Heights.rewriteState (leftField eq) (rightField eq)
    (Heights.birth _ _ _ _ old (Heights.boundAt (.conjLeft old) (active (success M p i hx))))))

def rowAll (k : Nat) (M p b x i : Term n) :
    Proof Δ (rowLaw k M p b x i) := by
  let A := rowLaw k (rise M) (rise p) (rise b) (rise x) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp
      (.conj (.eq _ _) (.eq _ _))
      (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,substRow,dropRise,Term.subst,Fin.cases_zero]
      exact rowFirst _ _ _ _ _
    · simp only [A,atSuccessor,substRow,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (rowStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substRow,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def debitState (ok : Proof Δ (Heights.state k p b)) :
    Proof Δ (Heights.state k p (debit b)) :=
  Heights.replaceControls _ (Heights.rewriteState (.refl _) (Frame.unpack b).symmEq ok)

def afterDraw (M i : Term n) (hx : Proof Δ (inBoard k b x))
    (ok : Proof Δ (Heights.state k p b)) :
    Proof Δ (Heights.state k (pagesAt k M p b x i) (boardAt k M p b x i)) :=
  .impElim (.impElim (rowAll _ _ _ _ _ _) hx) ok


end Capped
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
