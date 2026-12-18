import TimeTravelZF.BoundaryRowMembership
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

namespace Check
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open Travel.Birth (count boundedEdge diagram)
open Ledger.Seal

open Travel.Inputs.Archive

def identityLaw (k : Nat) (M p b x i : Term n) :=
  Formula.imp (inBoard k b x) (.imp (Identity.state k p b)
    (Identity.state k (pagesAt k M p b x i) (boardAt k M p b x i)))

theorem stateSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (p b : Term n) :
    (Identity.state k p b).subst σ = Identity.state k (p.subst σ) (b.subst σ) := by
  simp only [Identity.state,Identity.board,Identity.coherent,Identity.good,Color.valid,
    Identity.view,Identity.colors,mapped,indices,width,parts,Identity.Picture.all,
    Identity.archive,Entries.allAt,Inputs.passes,Inputs.bad,size,pair,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero]

theorem substIdentity {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b x i : Term n) :
    (identityLaw k M p b x i).subst σ =
      identityLaw k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (i.subst σ) := by
  simp only [identityLaw,stateSubst,inBoard,Internal.lower,pagesAt,boardAt,output,Permanent.run,
    runBatch,Target.pair,batchCode,width,pair,tl,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_ternary,Term.subst_unary]

def idFirst (k : Nat) (M p b x : Term n) :
    Proof Δ (identityLaw k M p b x .zero) := by
  have hx : Proof (Identity.state k p b :: inBoard k b x :: Δ) (inBoard k b x) :=
    .logical (.premise (.succ .zero))
  have eq := readBack (firstOutput M p hx)
  exact .impIntro (.impIntro (Identity.rewriteState (leftField eq) (rightField eq)
    (Identity.append _ _ _ _ _ (.logical (.premise .zero)))))

def idStep (ih : Proof Δ (identityLaw k M p b x i)) :
    Proof Δ (identityLaw k M p b x (.unary .succ i)) := by
  let A := inBoard k b x
  let B := Identity.state k p b
  have hx : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) hx)
    (.logical (.premise .zero))
  have eq := readBack (nextOutput (success M p i hx))
  exact .impIntro (.impIntro (Identity.rewriteState (leftField eq) (rightField eq)
    (Identity.append _ _ _ _ _ old)))

def identityAll (k : Nat) (M p b x i : Term n) :
    Proof Δ (identityLaw k M p b x i) := by
  let A := identityLaw k (rise M) (rise p) (rise b) (rise x) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp
      (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))
      (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,substIdentity,dropRise,Term.subst,Fin.cases_zero]
      exact idFirst _ _ _ _ _
    · simp only [A,atSuccessor,substIdentity,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (idStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substIdentity,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def debitState (ok : Proof Δ (Identity.state k p b)) :
    Proof Δ (Identity.state k p (debit b)) :=
  Identity.replaceControls _ (Identity.rewriteState (.refl _) (Frame.unpack b).symmEq ok)

def afterDraw (M i : Term n) (hx : Proof Δ (inBoard k b x))
    (ok : Proof Δ (Identity.state k p b)) :
    Proof Δ (Identity.state k (pagesAt k M p b x i) (boardAt k M p b x i)) :=
  .impElim (.impElim (identityAll _ _ _ _ _ _) hx) ok

end Check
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
