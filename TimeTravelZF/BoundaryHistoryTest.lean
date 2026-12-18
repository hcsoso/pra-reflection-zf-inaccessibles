import TimeTravelZF.BoundaryHistoryMoves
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

def localRule (k : Nat) (i g : Term n) :=
  transition k (header g) (row g i) (row g (.unary .succ i)) (command g i)

def schema (k : Nat) : Formula 2 := localRule k (.var 0) (.var 1)

def test (k : Nat) := Inputs.Test.code (schema k)

theorem free (k : Nat) : QuantifierFree (schema k) :=
  .imp (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))))))))) .falsum)
    (.imp (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))))))))) .falsum)
      (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))))))))))))))))))))

def args (i g : Term n) : Fin 2 → Term n := Fin.cases i (Fin.cases g Fin.elim0)

set_option maxHeartbeats 1600000 in
theorem instantiate (k : Nat) (i g : Term n) :
    (schema k).subst (args i g) = localRule k i g := by
  simp only [schema,localRule,transition,drawing,descending,resetRow,Target.board,Permanent.tag,returning,matchesRow,drawnRow,returned,
    header,command,row,pageAt,Env.get,chargedBody,Target.body,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Target.savedPage,addMove,Action.tag,
    Source.cell,firstTape,addr,Travel.fields,Target.pair,Merge.cap,Merge.output,Merge.image,remaining,Merge.translated,
    Merge.count,Travel.size,companions,mem,Return.ordinary,Return.tick,Return.history,
    Return.credit,Return.same,slot,Internal.lower,pair,fst,snd,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,
    Term.subst,Fin.cases_zero,args]
  all_goals rfl

def read (h : Proof Δ (Inputs.ok (test k) i g)) : Proof Δ (localRule k i g) := by
  rw [← instantiate]
  exact (Inputs.Test.correct (args i g) (free k)).take h

def certify (h : Proof Δ (localRule k i g)) : Proof Δ (Inputs.ok (test k) i g) := by
  rw [← instantiate] at h
  exact (Inputs.Test.correct (args i g) (free k)).give h

end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
