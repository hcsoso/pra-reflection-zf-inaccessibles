import TimeTravelZF.BoundaryAlignment
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Zero.PR
variable (seed : Program 1) (d t f : Program 3)

def runOld (N p i : Term n) :=
  Term.binary (Program.Replay.replay seed d t) (historyTerm i N p .nodeCode f) N

def machine := iterate (beginWith seed [.roof 0,.roof 0])
  (compose (Program.Replay.advance d t) Batch.extend chunkCode) f

def oldState (N p i : Term n) := previous (row (machine seed d t f) N p i)

def oldBase (b p : Term n) :
    Proof Δ (.eq (oldState seed d t f (.unary .succ b) p .zero)
      (runOld seed d t f (.unary .succ b) p .zero)) := by
  let N := Term.unary .succ b
  let l := [Birth.roof 0,.roof 0]
  let op := Program.Replay.advance d t
  have e := (baseRow (Δ := Δ) (beginWith seed l) (compose op Batch.extend chunkCode) f N p).eqTrans
    (beginEq seed l N p)
  have r := (mapTwo (Program.Replay.replay seed d t)
    (historyBase (Δ := Δ) N p .nodeCode f) (.refl N)).eqTrans (replayBase seed d t b)
  exact (mapOne .leftCode e).eqTrans ((pairFields.left _ _).eqTrans r.symmEq)

def oldStep (N p i : Term n)
    (ih : Proof Δ (.eq (oldState seed d t f N p i) (runOld seed d t f N p i))) :
    Proof Δ (.eq (oldState seed d t f N p (.unary .succ i))
      (runOld seed d t f N p (.unary .succ i))) := by
  let l := [Birth.roof 0,.roof 0]
  let op := Program.Replay.advance d t
  let prev := row (machine seed d t f) N p i
  let a := Term.ternary f N p i
  have e := (stepRow (Δ := Δ) (beginWith seed l) (compose op Batch.extend chunkCode) f N p i).eqTrans
    (combineEq op chunkCode N prev a)
  have r := (mapTwo (Program.Replay.replay seed d t)
    (historyNext (Δ := Δ) i N p .nodeCode f) (.refl N)).eqTrans
      (pairFields.replayNode seed d t _ _ _)
  exact (mapOne .leftCode e).eqTrans ((pairFields.left _ _).eqTrans
    ((mapThree op (.refl N) ih (.refl a)).eqTrans r.symmEq))

def oldAgreement (b p i : Term n) :
    Proof Δ (.eq (oldState seed d t f (.unary .succ b) p i)
      (runOld seed d t f (.unary .succ b) p i)) := by
  let L := oldState seed d t f (.unary .succ (rise b)) (rise p) (.var 0)
  let R := runOld seed d t f (.unary .succ (rise b)) (rise p) (.var 0)
  have h : Proof Δ ((Formula.eq L R).instantiate i) := by
    refine eqInd L R i ?_ ?_
    · simp only [L,R,oldState,previous,row,runOld,historyTerm,Formula.instantiate,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact oldBase seed d t f b p
    · simp only [L,R,oldState,previous,row,runOld,historyTerm,atSuccessor,Formula.subst,
        Term.subst_binary,Term.subst_ternary,Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact oldStep seed d t f _ _ _ assumeEq
  simpa only [L,R,oldState,previous,row,runOld,historyTerm,Formula.instantiate,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using h

end TimeTravelZF.Inaccessible.Deduction
