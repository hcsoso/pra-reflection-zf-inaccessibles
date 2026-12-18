import TimeTravelZF.BoundaryIdentityMoves
import TimeTravelZF.BoundaryGenerateInduction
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

open Travel.Inputs.Archive

def atRow (k : Nat) (policy : Program 3) (g i : Term n) :=
  let row := decode (word k policy g i)
  state k row.log row.board

def roofs (N i : Term n) (ok : Proof Δ (state k p b)) (len : Nat) :
    Proof Δ (state k (Series.logAt k N p b i len) (Series.body k N p b i len)) := by
  induction len with
  | zero => exact ok
  | succ j ih =>
    exact Identity.append N (Series.flag j) i .one
      (.binary (Machine.upperEdges k) (Series.body k N p b i j) i) ih

def start (policy : Program 3) (ok : Proof Δ (state k (header g).archive (header g).base)) :
    Proof Δ (atRow k policy g .zero) := by
  have initialWords := (zeroEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _)
  exact matched (src := seedRow k g (prior g)) (decodeEq initialWords)
    (roofs (header g).budget (header g).height ok 4)

def claim (k : Nat) (policy : Program 3) (g i : Term n) :=
  Formula.imp (atRow k policy g .zero)
    (.imp (Inputs.passes (checkCode k policy) i g) (atRow k policy g i))

def advance (ih : Proof Δ (claim k policy g i)) :
    Proof Δ (claim k policy g (.unary .succ i)) := by
  let A := atRow k policy g .zero
  let B := Inputs.passes (checkCode k policy) (.unary .succ i) g
  have ok : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih))
    (.logical (.premise (.succ .zero)))) (Inputs.previous ok)
  have guard := readGuard (Inputs.lastTest ok)
  exact .impIntro (.impIntro (Identity.next old
    (generatedStep ((nextEq _ _ _ _).eqTrans (updateEq _ _ _ _)) guard)))

theorem rowFree (k : Nat) (policy : Program 3) (g i : Term n) :
    QuantifierFree (atRow k policy g i) :=
  .conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)

set_option maxHeartbeats 1200000 in
theorem claimSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3) (g i : Term n) :
    (claim k policy g i).subst σ = claim k policy (g.subst σ) (i.subst σ) := by
  simp only [claim,atRow,state,board,coherent,good,Color.valid,view,colors,mapped,indices,width,parts,
    Picture.all,archive,Entries.allAt,Inputs.passes,Inputs.bad,size,pair,fst,snd,decode,word,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def iterate (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (claim k policy g i) := by
  let A := claim k policy (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (rowFree _ _ _ _) (.imp (.eq _ _) (rowFree _ _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (Identity.advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def checked (ok : Proof Δ (state k (header g).archive (header g).base))
    (steps : Proof Δ (Inputs.passes (checkCode k policy) i g)) :
    Proof Δ (atRow k policy g i) :=
  .impElim (.impElim (iterate _ _ _ _) (start policy ok)) steps

def checkedInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.imp (state k (header (.var 1)).archive (header (.var 1)).base)
      (.imp (Inputs.passes (checkCode k policy) (.var 0) (.var 1))
        (atRow k policy (.var 1) (.var 0)))))) :=
  .allIntro (.allIntro (.impIntro (.impIntro
    (checked (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

def generated {extra : Program 3} (rule : Rule k policy extra)
    (pre : Proof Δ (incoming k (fst g) (prior g)))
    (inv : Proof Δ (holds extra g J .zero))
    (ok : Proof Δ (state k (header g).archive (header g).base)) :
    Proof Δ (atRow k policy g J) :=
  checked ok (verified rule pre inv)

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
