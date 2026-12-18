import TimeTravelZF.BoundaryIdentityBirth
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
variable {dst : Row n}

def rewriteState (log : Proof Δ (.eq q p)) (eq : Proof Δ (.eq u b))
    (ok : Proof Δ (state k p b)) : Proof Δ (state k q u) := by
  have row := givePage (.conjLeft ok)
  have saved := (mapTwo (Inputs.check (Entries.step (Inputs.Test.code (boardSchema k))))
    (mapOne Lists.size log) (mapTwo .pairCode log log)).eqTrans (.conjRight ok)
  refine .conjIntro ?_ saved
  rw [← boardInst]
  exact (Inputs.Test.correct _ (boardFree k)).take
    ((mapTwo (Inputs.Test.code (boardSchema k)) eq log).eqTrans row)

def replaceControls (t : Term n) (ok : Proof Δ (state k p (Target.body d g m s))) :
    Proof Δ (state k p (Target.body d g m t)) := by
  let b := Target.body d g m s
  let u := Target.body d g m t
  have dots : Proof Δ (.eq (fst u) (fst b)) :=
    (pairFields.left d _).eqTrans (pairFields.left d _).symmEq
  have graph : Proof Δ (.eq (parts u) (parts b)) :=
    (leftField (rightField (Proof.refl u))).eqTrans (leftField (rightField (Proof.refl b))).symmEq
  have len : Proof Δ (.eq (width k u) (width k b)) :=
    (Permanent.widthEq _ _).eqTrans ((mapTwo .add (.refl _) (mapOne Lists.size dots)).eqTrans
      (Permanent.widthEq _ _).symmEq)
  have keepDot : ∀ {Γ : List (Formula n)} {x a : Term n},
      Proof Γ (Return.ordinary k b x a) → Proof Γ (Return.ordinary k u x a) := by
    intro Γ x a hit
    have le := ordinaryBound hit
    have ds : Proof Γ (.eq (fst u) (fst b)) :=
      (pairFields.left d _).eqTrans (pairFields.left d _).symmEq
    exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup ds (.refl _)).eqTrans
      ((Return.readEq _ le).symmEq.eqTrans hit))
  refine .conjIntro (.conjIntro (Color.change (mapOne .leftCode graph)
    (extend (.conjLeft (.conjLeft ok)) (fun hx =>
      replaceBound (PRA.under _ len.symmEq) (.refl _) hx) keepDot)) (Picture.collect ?_)) (.conjRight ok)
  intro P a hit
  have src := Travel.Reindex.search (changeMem (PRA.under P dots.symmEq) hit)
  have row := Picture.get (PRA.under P (.conjRight (.conjLeft ok))) src
  refine .conjIntro (.conjLeft row) (Picture.build ?_)
  intro Q j lt
  have old := Picture.read (PRA.under Q (.conjRight row)) lt
  have hx := Proof.conjLeft (.conjRight old)
  have hy := replaceBound (PRA.under Q (PRA.under P len.symmEq)) (.refl _) hx
  exact .conjIntro (.conjLeft old) (.conjIntro hy (Ledger.transitive (.conjRight (.conjRight old))
    (Identity.intro hx hy (keep hx keepDot))))

def matched (eq : Proof Δ (matchesRow dst src)) (old : Proof Δ (state k src.log src.board)) :
    Proof Δ (state k dst.log dst.board) :=
  rewriteState (.conjLeft eq) (.conjLeft (.conjRight eq)) old

def drawStep (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (state k dst.log dst.board) := by
  have pre := rewriteState (.refl _) (Proof.conjLeft ok).symmEq old
  exact matched (.conjRight (.conjRight ok))
    (append cfg.budget .zero i f x (replaceControls (pair r s) pre))

def roofs (N i : Term n) (ok : Proof Δ (state k p b)) (len : Nat) :
    Proof Δ (state k (Series.logAt k N p b i len) (Series.body k N p b i len)) := by
  induction len with
  | zero => exact ok
  | succ j ih =>
    exact Identity.append N (Series.flag j) i .one
      (.binary (Machine.upperEdges k) (Series.body k N p b i j) i) ih

def pairStep (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (state k dst.log dst.board) := by
  have pre := rewriteState (.refl _) (Proof.conjLeft ok).symmEq old
  exact matched (.conjRight (.conjRight ok))
    (roofs cfg.budget a (replaceControls (pair r s) pre) 2)

def anyDraw (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (state k dst.log dst.board) :=
  casesOf ok (drawStep (PRA.under _ old) (.logical (.premise .zero)))
    (pairStep (PRA.under _ old) (.logical (.premise .zero)))

def resetStep (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (descending k cfg src dst d g m s x)) :
    Proof Δ (state k dst.log dst.board) := by
  have pre := rewriteState (.refl _) (Proof.conjLeft ok).symmEq old
  exact matched (.conjRight (.conjRight ok)) (replaceControls (pair cfg.budget (.unary .succ x)) pre)

def returnStep (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (state k dst.log dst.board) := by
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
  have positive := positiveOf (extendBound (.conjLeft h10) (incBound (fitOfGap (zeroAdd dst.grade))))
  have guard : Return.Guards Δ k cfg.budget src.log src.board x y s r a d v g w :=
    ⟨.conjLeft ok,.conjLeft h1,.conjLeft h2,.conjLeft h3,.conjLeft h4,.conjLeft h5,
      .conjLeft h6,positive,.conjLeft h7,.conjLeft h8,.conjLeft h9⟩
  exact matched (.conjRight h11) (travel guard old)

def other (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (state k dst.log dst.board) :=
  casesOf ok (resetStep (PRA.under _ old) (.logical (.premise .zero)))
    (returnStep (PRA.under _ old) (.logical (.premise .zero)))

def next (old : Proof Δ (state k src.log src.board)) (ok : Proof Δ (History.transition k cfg src dst t)) :
    Proof Δ (state k dst.log dst.board) :=
  casesOf ok (Identity.anyDraw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
