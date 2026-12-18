import TimeTravelZF.BoundaryTableNestedInstance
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

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
namespace Reflexivity
variable {dst : Row n}

def onBoard (k : Nat) (p b : Term n) := Color.Checked.diagonal (snapshot k p b)

def transferBoard (len : Proof Δ (.eq (width k u) (width k b)))
    (edges : Proof Δ (.eq (parts u) (parts b))) (old : Proof Δ (onBoard k p b)) :
    Proof Δ (onBoard k q u) := by
  have sizeEq := (Prefix.Check.countEq (Δ := Δ) (archive k q) k u).eqTrans
    (len.eqTrans (Prefix.Check.countEq (archive k p) k b).symmEq)
  have dia := (Prefix.Check.graphEq (Δ := Δ) (archive k q) k u).eqTrans
    (edges.eqTrans (Prefix.Check.graphEq (archive k p) k b).symmEq)
  refine Color.Checked.build ?_
  intro P y live
  have prior := Color.Checked.read (PRA.under P old) (replaceBound (PRA.under P sizeEq) (.refl _) live)
  have edge := changeMem (mapOne .leftCode (PRA.under P dia))
    (Proof.conjLeft (Proof.conjRight (Proof.conjRight prior)))
  exact .conjIntro live (.conjIntro live (.conjIntro edge edge))

def changeBoard (eq : Proof Δ (.eq u b)) (old : Proof Δ (onBoard k p b)) :
    Proof Δ (onBoard k q u) :=
  transferBoard (mapOne (Machine.width k) eq) (mapOne .leftCode (mapOne .rightCode eq)) old

def replaceControls (t : Term n) (ok : Proof Δ (onBoard k p (Target.body d g m s))) :
    Proof Δ (onBoard k p (Target.body d g m t)) := by
  let b := Target.body d g m s
  let u := Target.body d g m t
  have dots : Proof Δ (.eq (fst u) (fst b)) :=
    (pairFields.left d _).eqTrans (pairFields.left d _).symmEq
  have graph : Proof Δ (.eq (parts u) (parts b)) :=
    (leftField (rightField (Proof.refl u))).eqTrans (leftField (rightField (Proof.refl b))).symmEq
  have len : Proof Δ (.eq (width k u) (width k b)) :=
    (Permanent.widthEq _ _).eqTrans ((mapTwo .add (.refl _) (mapOne Lists.size dots)).eqTrans
      (Permanent.widthEq _ _).symmEq)
  exact transferBoard len graph ok

def matched (eq : Proof Δ (matchesRow dst src)) (old : Proof Δ (onBoard k src.log src.board)) :
    Proof Δ (onBoard k dst.log dst.board) :=
  changeBoard (.conjLeft (.conjRight eq)) old

/-- Every nonempty roof batch ends with a birth, including the four
initial roofs, regardless of the edges on the incoming board. -/
def roofs (k : Nat) (N p b i : Term n) (len : Nat) :
    Proof Δ (onBoard k (Series.logAt k N p b i (len+1)) (Series.body k N p b i (len+1))) :=
  afterDiagonal (k := k) (N := N) (p := Series.logAt k N p b i len)
    (b := Series.body k N p b i len) (c := Series.flag len) (i := i) (f := .one)
    (e := .binary (Machine.upperEdges k) (Series.body k N p b i len) i) _ (.refl _)

def drawStep (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (onBoard k dst.log dst.board) :=
  afterDiagonal (k := k) (N := cfg.budget) (p := src.log) (b := chargedBody d g m r s)
    (c := .zero) (i := i) (f := f) (e := x) _ (.conjLeft (.conjRight (.conjRight (.conjRight ok))))

def pairStep (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (onBoard k dst.log dst.board) :=
  matched (.conjRight (.conjRight ok)) (roofs k cfg.budget src.log (chargedBody d g m r s) a 1)

def anyDraw (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (onBoard k dst.log dst.board) :=
  casesOf ok (drawStep (.logical (.premise .zero))) (pairStep (.logical (.premise .zero)))

def resetStep (old : Proof Δ (onBoard k src.log src.board))
    (ok : Proof Δ (descending k cfg src dst d g m s x)) :
    Proof Δ (onBoard k dst.log dst.board) := by
  have pre := changeBoard (q := src.log) (Proof.conjLeft ok).symmEq old
  exact matched (.conjRight (.conjRight ok)) (replaceControls (pair cfg.budget (.unary .succ x)) pre)

def returnStep
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (onBoard k dst.log dst.board) := by
  have h1 := Proof.conjRight ok
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have h10 := Proof.conjRight h9
  have h11 := Proof.conjRight h10
  exact matched (.conjRight h11)
    (Color.Checked.build (fun {_} => Paste.diagonal k (archive k src.log) v src.board (Travel.fields a d g r y)))

def other (old : Proof Δ (onBoard k src.log src.board))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (onBoard k dst.log dst.board) :=
  casesOf ok (resetStep (PRA.under _ old) (.logical (.premise .zero)))
    (returnStep (.logical (.premise .zero)))

def next (old : Proof Δ (onBoard k src.log src.board)) (ok : Proof Δ (History.transition k cfg src dst t)) :
    Proof Δ (onBoard k dst.log dst.board) :=
  casesOf ok (anyDraw (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))


def atRow (k : Nat) (policy : Program 3) (g i : Term n) :=
  let row := Generate.decode (Generate.word k policy g i)
  onBoard k row.log row.board

def start (k : Nat) (policy : Program 3) (g : Term n) :
    Proof Δ (atRow k policy g .zero) := by
  let h := header g
  have e := (zeroEq (Δ := Δ) k policy g).eqTrans (seedEq _ _ _)
  exact matched (src := seedRow k g (prior g)) (decodeEq e)
    (roofs k h.budget h.archive h.base h.height 3)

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
  exact .impIntro (.impIntro (Reflexivity.next old
    (generatedStep ((nextEq _ _ _ _).eqTrans (updateEq _ _ _ _)) guard)))

theorem rowFree (k : Nat) (policy : Program 3) (g i : Term n) :
    QuantifierFree (atRow k policy g i) :=
  .eq _ _

theorem claimSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3) (g i : Term n) :
    (claim k policy g i).subst σ = claim k policy (g.subst σ) (i.subst σ) := by
  simp only [claim,atRow,onBoard,Color.Checked.diagonal,snapshot,archive,Prefix.Check.paged,
    Prefix.Check.body,Prefix.Check.entries,Travel.Birth.count,Travel.dots,controls,parts,
    mapped,indices,width,Inputs.passes,Inputs.bad,size,pair,fst,snd,Generate.decode,Generate.word,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def iterate (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (claim k policy g i) := by
  let A := claim k policy (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (rowFree _ _ _ _) (.imp (.eq _ _) (rowFree _ _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (Reflexivity.advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def checked (steps : Proof Δ (Inputs.passes (checkCode k policy) i g)) :
    Proof Δ (atRow k policy g i) :=
  .impElim (.impElim (iterate _ _ _ _) (start _ _ _)) steps

def checkedInPRA (k : Nat) (policy : Program 3) : Proof (n := 0) []
    (.all (.all (.imp (Inputs.passes (checkCode k policy) (.var 0) (.var 1))
      (atRow k policy (.var 1) (.var 0))))) :=
  .allIntro (.allIntro (.impIntro (checked (.logical (.premise .zero)))))

end Reflexivity
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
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
