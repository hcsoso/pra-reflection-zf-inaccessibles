import TimeTravelZF.BoundaryGenerateCheck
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

def relation (k : Nat) (a v R t : Term n) :=
  History.transition k (config a) (decode v) (decode R) t

set_option maxHeartbeats 1400000 in
theorem relationSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (a v R t : Term n) :
    (relation k a v R t).subst σ =
      relation k (a.subst σ) (v.subst σ) (R.subst σ) (t.subst σ) := by
  simp only [relation,History.transition,eitherDraw,pairing,numberSubst,pairRow,Series.logAt,Series.body,Series.stage,Series.flag,Series.tapeAt,Series.batchAt,roof,roofLabel,
    drawing,descending,resetRow,Target.board,Permanent.tag,returning,matchesRow,drawnRow,returned,
    config,decode,chargedBody,Target.body,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Target.savedPage,addMove,Action.tag,
    Source.cell,firstTape,addr,Travel.fields,Target.pair,Merge.cap,Merge.output,Merge.image,remaining,Merge.translated,
    Merge.count,Travel.size,companions,mem,Return.ordinary,Return.tick,Return.history,
    Return.credit,Return.same,slot,Internal.lower,pair,fst,snd,Formula.neg,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one]

def changeHeader (eq : Proof Δ (.eq a S))
    (ok : Proof Δ (relation k a v R t)) : Proof Δ (relation k S v R t) := by
  let P := relation k (.var 0) (rise v) (rise R) (rise t)
  have inst (x : Term n) : P.instantiate x = relation k x v R t := by
    simp only [P,Formula.instantiate,relationSubst,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  exact .replace P eq (by rw [inst]; exact ok)

def changeSource (eq : Proof Δ (.eq v S))
    (ok : Proof Δ (relation k a v R t)) : Proof Δ (relation k a S R t) := by
  let P := relation k (rise a) (.var 0) (rise R) (rise t)
  have inst (x : Term n) : P.instantiate x = relation k a x R t := by
    simp only [P,Formula.instantiate,relationSubst,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  exact .replace P eq (by rw [inst]; exact ok)

def changeCommand (eq : Proof Δ (.eq t S))
    (ok : Proof Δ (relation k a v R t)) : Proof Δ (relation k a v R S) := by
  let P := relation k (rise a) (rise v) (rise R) (.var 0)
  have inst (x : Term n) : P.instantiate x = relation k a v R x := by
    simp only [P,Formula.instantiate,relationSubst,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  exact .replace P eq (by rw [inst]; exact ok)

/-- This condition only reads the policy input and current registers.
It contains no equality for a proposed output row. -/
def permitted (k : Nat) (policy : Program 3) (g i : Term n) :=
  let z := choiceAt k policy g i
  commandGuard k (header g) (decode (word k policy g i)) (raw z) z

def link (le : Proof Δ (Internal.lower J (.unary .succ i)))
    (guard : Proof Δ (permitted k policy g i)) :
    Proof Δ (localRule k i (table k policy g J)) := by
  let T := table k policy g J
  have eq := (wordEq k policy g le).eqTrans ((nextEq k policy g i).eqTrans (updateEq _ _ _ _))
  have step := generatedStep eq guard
  have head : Proof Δ (.eq (fst T) (fst g)) := pairFields.left _ _
  have source := wordEq k policy g (withinPrev le)
  have cmd := rightField (readback k policy g (withinPrev le))
  exact changeCommand cmd.symmEq (changeSource source.symmEq (changeHeader head.symmEq step))

end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
