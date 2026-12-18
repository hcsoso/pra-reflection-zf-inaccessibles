import TimeTravelZF.BoundaryRegionState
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

namespace Region
open Travel.Agreement.ProofTree.Depth

namespace Archive
open Travel.Inputs.Archive
variable {dst : Row n}


def planned (N c : Term n) (old : Proof Δ (state k p b))
    (h : Proof Δ (.eq (.binary (Machine.plan k) b a) (.unary .succ (tag i f e)))) :
    Proof Δ (state k (savedPage p b) (afterBirth k N p b c (tag i f e))) := by
  have id₀ := Proof.conjLeft old
  exact .conjIntro (Identity.append N c i f e id₀)
    (.conjIntro (draw N p c (.conjLeft (.conjLeft id₀)) (.conjLeft (.conjRight old)) h) (store old))

def addRoof (N c i : Term n) (old : Proof Δ (state k p b)) :
    Proof Δ (state k (savedPage p b) (afterBirth k N p b c (roofLabel k b i))) := by
  let edges := Term.binary (Machine.upperEdges k) b i
  have id₀ := Proof.conjLeft old
  have prev := Proof.conjLeft (Proof.conjRight old)
  exact .conjIntro (Identity.append N c i .one edges id₀)
    (.conjIntro (.conjIntro (roof N p c i (.conjLeft (.conjLeft id₀)) (.conjLeft prev))
      (Marks.birth N p c i .one edges (.conjRight prev))) (store old))

def matched (eq : Proof Δ (matchesRow dst src)) (old : Proof Δ (state k src.log src.board)) :
    Proof Δ (state k dst.log dst.board) :=
  rewriteState (.conjLeft eq) (.conjLeft (.conjRight eq)) old

def drawStep (old : Proof Δ (state k src.log src.board))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (state k dst.log dst.board) := by
  have pre := rewriteState (.refl _) (Proof.conjLeft ok).symmEq old
  exact matched (.conjRight (.conjRight ok))
    (planned cfg.budget .zero (replaceControls (pair r s) pre) (.conjLeft (.conjRight ok)))

def roofs (N i : Term n) (ok : Proof Δ (state k p b)) (len : Nat) :
    Proof Δ (state k (Series.logAt k N p b i len) (Series.body k N p b i len)) := by
  induction len with
  | zero => exact ok
  | succ j ih =>
    exact addRoof N (Series.flag j) i ih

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
  casesOf ok (Archive.anyDraw (PRA.under _ old) (.logical (.premise .zero)))
    (other (PRA.under _ old) (.logical (.premise .zero)))


end Archive

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
