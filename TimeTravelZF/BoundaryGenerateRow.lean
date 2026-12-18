import TimeTravelZF.BoundaryHistoryCertificate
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

/-- The policy sees the move number, the generated registers and the
original input. It supplies a command, not a proposed next row. -/
def encode (r : Row n) :=
  (pair (pair (pair r.log r.board) (pair r.key (pair r.marker r.amount))) (pair (pair r.first (pair r.second r.domain)) (pair r.graph (pair r.grade r.tape))))

def decode (t : Term n) : Row n :=
  ⟨(fst (fst (fst t))),
    (snd (fst (fst t))),
    (fst (snd (fst t))),
    (fst (snd (snd (fst t)))),
    (snd (snd (snd (fst t)))),
    (fst (fst (snd t))),
    (fst (snd (fst (snd t)))),
    (snd (snd (fst (snd t)))),
    (fst (snd (snd t))),
    (fst (snd (snd (snd t)))),
    (snd (snd (snd (snd t))))⟩

def leftField (e : Proof Δ (.eq t (pair a b))) : Proof Δ (.eq (fst t) a) :=
  (mapOne .leftCode e).eqTrans (pairFields.left _ _)
def rightField (e : Proof Δ (.eq t (pair a b))) : Proof Δ (.eq (snd t) b) :=
  (mapOne .rightCode e).eqTrans (pairFields.right _ _)

def decodeEq {src : Row n} (e : Proof Δ (.eq t (encode src))) :
    Proof Δ (matchesRow (decode t) src) :=
  .conjIntro (leftField (leftField (leftField e)))
    (.conjIntro (rightField (leftField (leftField e)))
    (.conjIntro (leftField (rightField (leftField e)))
    (.conjIntro (leftField (rightField (rightField (leftField e))))
    (.conjIntro (rightField (rightField (rightField (leftField e))))
    (.conjIntro (leftField (leftField (rightField e)))
    (.conjIntro (leftField (rightField (leftField (rightField e))))
    (.conjIntro (rightField (rightField (leftField (rightField e))))
    (.conjIntro (leftField (rightField (rightField e)))
    (.conjIntro (leftField (rightField (rightField (rightField e))))
      (rightField (rightField (rightField (rightField e)))))))))))))

def config (a : Term n) : Header n :=
  let b := snd (snd (fst a))
  ⟨fst (fst a), fst (snd (fst a)),
    chargedBody (fst b) (fst (snd b)) (fst (snd (snd b))) (.unary .succ (fst (snd (snd (snd b)))))
      (snd (snd (snd (snd b)))),
    fst (snd a), fst (snd (snd a)), snd (snd (snd a))⟩

def startWord (k : Nat) (a t : Term n) :=
  let cfg := config a
  let N := cfg.budget
  let h := cfg.archive
  let u := cfg.base
  let i := cfg.height
  let j := Series.handle k N h u i 2
  let z := Series.handle k N h u i 3
  encode ⟨Series.logAt k N h u i 4, Series.body k N h u i 4, j, z, N, indices j, indices z,
    cfg.domain, cfg.graph, N, Series.tapeAt k t i 4⟩

def seed (k : Nat) : Program 2 := Inputs.Test.term (startWord k (.var 0) (.var 1))

set_option maxHeartbeats 1400000 in
theorem startSubst (k : Nat) (a t : Term n) :
    (startWord k (.var 0) (.var 1)).subst (args a t) = startWord k a t := by
  have logs := fun (N h u j : Term 2) (len : Nat) => (seriesSubst (args a t) k N h u j len).1
  have boards := fun (N h u j : Term 2) (len : Nat) => (seriesSubst (args a t) k N h u j len).2
  simp only [startWord,encode,config,Series.tapeAt,Series.handle,Series.batchAt,addMove,
    Action.tag,Source.cell,roof,indices,width,chargedBody,Target.body,Target.pair,
    pair,fst,snd,Term.subst_binary,Term.subst_unary,Term.subst_zero,logs,boards,Term.subst]
  all_goals rfl

def seedEq (k : Nat) (a t : Term n) :
    Proof Δ (.eq (.binary (seed k) a t) (startWord k a t)) := by
  rw [← startSubst]
  exact Inputs.Test.termEq (args a t) _

end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
