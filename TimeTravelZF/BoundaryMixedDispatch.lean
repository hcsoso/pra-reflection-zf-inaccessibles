import TimeTravelZF.BoundaryMixedReduction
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

namespace Mixed

def original (t : Term n) := delegate (ordinary t)
def numeralRow (x i : Term n) := delegate (request x i)

def originalOK (source : Proof Δ (.eq v w)) (cmd : Proof Δ (.eq z (original t)))
    (ok : Proof Δ (standardGuard k a w t)) : Proof Δ (guard k a v z) :=
  .conjIntro (.impIntro (PRA.under _ (Batch.normalOK source (rightField cmd) ok)))
    (Generate.miss (leftField cmd))

def originalEq (source : Proof Δ (.eq v w)) (cmd : Proof Δ (.eq z (original t))) (k : Nat) (a : Term n) :
    Proof Δ (.eq (update k a v z) (.ternary (updateCode k) a w t)) :=
  (mapThree .ifZero (leftField cmd) (Batch.machineEq k a v (snd z)) (.refl _)).eqTrans
    ((zeroBranch _ _).eqTrans (Batch.normalEq source (rightField cmd) k a))

def numeralOK (cmd : Proof Δ (.eq z (numeralRow x i)))
    (ok : Proof Δ (Batch.allowed k (decode v) x)) (a : Term n) :
    Proof Δ (guard k a v z) :=
  .conjIntro (.impIntro (PRA.under _ (Batch.rowOK (rightField cmd) ok a v rfl)))
    (Generate.miss (leftField cmd))

def numeralEq (cmd : Proof Δ (.eq z (numeralRow x i))) (k : Nat) (a v : Term n) :
    Proof Δ (.eq (update k a v z) (encode (write k (config a) (decode v) x i))) :=
  (mapThree .ifZero (leftField cmd) (Batch.machineEq k a v (snd z)) (.refl _)).eqTrans
    ((zeroBranch _ _).eqTrans (Batch.rowEq (rightField cmd) k a v))

def insertionOK (cmd : Proof Δ (.eq z (requestInsert x)))
    (ok : Proof Δ (Insertion.allowed k (decode v) x)) (a : Term n) :
    Proof Δ (guard k a v z) := by
  have base := rightField cmd
  have pos := Proof.conjRight ok
  have board := replaceBound (.refl _) (mapOne .succ base.symmEq) (Proof.conjLeft pos)
  have lev := replaceBound (.refl _) (mapTwo (Machine.level k) (.refl _) base.symmEq)
    (Proof.conjRight pos)
  have tag := (mapOne .pred (leftField cmd)).eqTrans (predSucc .zero)
  refine .conjIntro (.impIntro (.absurd ?_)) (Generate.skip
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (.conjLeft ok) (.conjIntro board lev))))
      (Generate.miss tag)))
  exact .impElim (.succNotZero .zero) ((PRA.under _ (leftField cmd).symmEq).eqTrans assumeEq)

def insertionEq (cmd : Proof Δ (.eq z (requestInsert x))) (k : Nat) (a v : Term n) :
    Proof Δ (.eq (update k a v z) (encode (Insertion.issue k (config a) (decode v) x))) := by
  let t := requestInsert x
  have out := (machineEq (Δ := Δ) k a v z).symmEq.eqTrans
    ((mapThree (machine k) (.refl a) (.refl v) cmd).eqTrans (machineEq k a v t))
  let P := Formula.eq (rise (update k a v z))
    (encode (Insertion.issue k (config (rise a)) (decode (rise v)) (.var 0)))
  have inst (y : Term n) : P.instantiate y = Formula.eq (update k a v z)
      (encode (Insertion.issue k (config a) (decode v) y)) := by
    simp only [P,Formula.instantiate,Formula.subst,dropRise,encode,Insertion.issue,Insertion.row,
      Insertion.log,Insertion.board,Insertion.firstLog,Insertion.secondLog,Insertion.firstRoof,
      Insertion.base,Insertion.batch,Permanent.roof,Permanent.insert,level,Target.savedPage,
      afterBirth,enlarged,glue,arrows,insertLabel,roofLabel,Term.subst_one,config,decode,debit,
      charge,pointer,parts,companions,controls,chargedBody,Target.body,Target.pair,addMove,Source.cell,
      Action.tag,pair,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,
      Term.subst,Fin.cases_zero]
  rw [← inst]
  apply Proof.replace P (pairFields.right (.one : Term n) x)
  rw [inst]
  exact out.eqTrans ((mapThree .ifZero (pairFields.left _ _) (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans ((mapThree .ifZero
      ((mapOne .pred (pairFields.left _ _)).eqTrans (predSucc .zero)) (.refl _) (.refl _)).eqTrans
      (zeroBranch _ _))))

def insertStep (passedSoFar : Proof Δ (Inputs.passes (check k policy) i g))
    (cmd : Proof Δ (.eq (action k policy g i) (requestInsert x)))
    (ok : Proof Δ (Insertion.allowed k (now k policy g i) x)) :
    Proof Δ (.conj (Inputs.passes (check k policy) (.unary .succ i) g)
      (matchesRow (now k policy g (.unary .succ i))
        (Insertion.issue k (header g) (now k policy g i) x))) :=
  .conjIntro ((Inputs.yes (give (policy := policy) (g := g) (i := i) (insertionOK cmd ok (fst g)))).eqTrans passedSoFar)
    (decodeEq ((succEq k policy g i).eqTrans (insertionEq cmd k (fst g) (reg k policy g i))))

def roofsOK (cmd : Proof Δ (.eq z (requestRoofs x)))
    (ok : Proof Δ (nonzeroTerm (Frame.fuel (decode v).board))) (k : Nat) (a : Term n) :
    Proof Δ (guard k a v z) := by
  have tag := (mapOne .pred (leftField cmd)).eqTrans (predSucc .one)
  refine .conjIntro (.impIntro (.absurd ?_)) (Generate.skip
    (.conjIntro (.impIntro (.absurd ?_)) (Generate.skip ok)))
  · exact .impElim (.succNotZero .one) ((PRA.under _ (leftField cmd).symmEq).eqTrans assumeEq)
  · exact .impElim (.succNotZero .zero) ((PRA.under _ tag.symmEq).eqTrans assumeEq)

def roofsEq (cmd : Proof Δ (.eq z (requestRoofs x))) (k : Nat) (a v : Term n) :
    Proof Δ (.eq (update k a v z) (encode (Roofs.write k (config a) (decode v) (.unary .succ x)))) := by
  let P := Formula.eq (rise (update k a v z))
    (encode (Roofs.write k (config (rise a)) (decode (rise v)) (.unary .succ (.var 0))))
  have inst (y : Term n) : P.instantiate y = Formula.eq (update k a v z)
      (encode (Roofs.write k (config a) (decode v) (.unary .succ y))) := by
    simp only [P,Formula.instantiate,Formula.subst,dropRise,encode,Roofs.write,Series.Dynamic.pagesAt,
      Series.Dynamic.boardAt,Series.Dynamic.output,Permanent.run,runBatch,Series.Dynamic.batchCode,
      config,decode,debit,charge,pointer,parts,companions,controls,chargedBody,Target.body,Target.pair,
      addMove,Source.cell,Action.tag,pair,tl,fst,snd,Term.subst_binary,Term.subst_unary,
      Term.subst_zero,Term.subst,Fin.cases_zero]
  rw [← inst]
  apply Proof.replace P (rightField cmd)
  rw [inst]
  have tag := (mapOne .pred (leftField cmd)).eqTrans (predSucc .one)
  exact (mapThree .ifZero (leftField cmd) (.refl _) (.refl _)).eqTrans
    ((succBranch _ _ _).eqTrans ((mapThree .ifZero tag (.refl _) (.refl _)).eqTrans
      (succBranch _ _ _)))

def roofsStep (passedSoFar : Proof Δ (Inputs.passes (check k policy) i g))
    (cmd : Proof Δ (.eq (action k policy g i) (requestRoofs x)))
    (ok : Proof Δ (nonzeroTerm (Frame.fuel (now k policy g i).board))) :
    Proof Δ (.conj (Inputs.passes (check k policy) (.unary .succ i) g)
      (matchesRow (now k policy g (.unary .succ i))
        (Roofs.write k (header g) (now k policy g i) (.unary .succ x)))) :=
  .conjIntro ((Inputs.yes (give (policy := policy) (g := g) (i := i)
    (roofsOK (v := reg k policy g i) cmd ok k (fst g)))).eqTrans passedSoFar)
    (decodeEq ((succEq k policy g i).eqTrans (roofsEq cmd k (fst g) (reg k policy g i))))

end Mixed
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
