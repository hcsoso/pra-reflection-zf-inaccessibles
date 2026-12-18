import TimeTravelZF.BoundaryHistoryReplay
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

variable {cfg : Header n} {src dst : Row n}

def extendsBy (x y d : Term n) :=
  Formula.conj (.eq (.binary Lists.drop d y) x)
    (.eq (.unary Lists.size y) (plus (.unary Lists.size x) d))

def lastTape (ok : Proof Δ (matchesRow dst src)) : Proof Δ (.eq dst.tape src.tape) :=
  .conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (ok))))))))))

def extendTape {act : Action} (e : Proof Δ (.eq y (addMove k t act a)))
    (old : Proof Δ (extendsBy x t d)) :
    Proof Δ (extendsBy x y (.unary .succ d)) := by
  have eq := e.eqTrans (snocEq _ _)
  exact .conjIntro
    ((mapTwo Lists.drop (.refl _) eq).eqTrans ((dropCons _ _ _).eqTrans (.conjLeft old)))
    ((mapOne Lists.size eq).eqTrans ((sizeCons _ _).eqTrans
      ((mapOne .succ (.conjRight old)).eqTrans (addSucc _ _).symmEq)))

def travelLength (old : Proof Δ (extendsBy t src.tape q))
    (ok : Proof Δ (returning k cfg src dst x y s r a d v g w)) :
    Proof Δ (extendsBy t dst.tape (.unary .succ q)) :=
  extendTape (act := .travel) (k := k) (a := addr x y s r)
    (lastTape (src := returned k src x y s r a d v g dst.grade) (dst := dst) (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (ok)))))))))))))) old

def otherLength (old : Proof Δ (extendsBy t src.tape q))
    (ok : Proof Δ (.imp (descending k cfg src dst d g m c j).neg
      (returning k cfg src dst x y s r a A v B w))) :
    Proof Δ (extendsBy t dst.tape (.unary .succ q)) := by
  refine casesOf ok ?_ (travelLength (PRA.under _ old) (.logical (.premise .zero)))
  have hit : Proof (descending k cfg src dst d g m c j :: Δ)
      (descending k cfg src dst d g m c j) := .logical (.premise .zero)
  exact extendTape (k := k) (act := .descend) (a := j)
    (lastTape (dst := dst) (src := resetRow k cfg src d g m j) (.conjRight (.conjRight hit)))
    (PRA.under _ old)

def drawLength (old : Proof Δ (extendsBy t src.tape q))
    (ok : Proof Δ (drawing k cfg src dst d g m r s a i f x)) :
    Proof Δ (extendsBy t dst.tape (.unary .succ q)) :=
  extendTape (k := k) (act := .draw) (a := cell a .zero)
    (lastTape (dst := dst) (src := drawnRow k cfg src d g m r s a i f x)
      (.conjRight (.conjRight ok))) old

def pairLength (old : Proof Δ (extendsBy t src.tape q))
    (ok : Proof Δ (pairing k cfg src dst d g m r s a)) :
    Proof Δ (extendsBy t dst.tape (.unary .succ q)) :=
  extendTape (k := k) (act := .draw) (a := Series.batchAt a 2)
    (lastTape (dst := dst) (src := pairRow k cfg src d g m r s a) (.conjRight (.conjRight ok))) old

def anyLength (old : Proof Δ (extendsBy t src.tape q))
    (ok : Proof Δ (eitherDraw k cfg src dst d g m r s a i f x)) :
    Proof Δ (extendsBy t dst.tape (.unary .succ q)) :=
  casesOf ok (drawLength (PRA.under _ old) (.logical (.premise .zero)))
    (pairLength (PRA.under _ old) (.logical (.premise .zero)))

def oneMore (old : Proof Δ (extendsBy t src.tape q))
    (ok : Proof Δ (transition k cfg src dst x)) :
    Proof Δ (extendsBy t dst.tape (.unary .succ q)) :=
  casesOf ok (anyLength (PRA.under _ old) (.logical (.premise .zero)))
    (otherLength (PRA.under _ old) (.logical (.premise .zero)))

def tapeEq (g : Term n) (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (row g i).tape (row g j).tape) :=
  mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (mapOne .leftCode (mapTwo getDefault (.refl _) e)))))

def endEq (e : Proof Δ (.eq y t)) (old : Proof Δ (extendsBy x t d)) : Proof Δ (extendsBy x y d) :=
  .conjIntro ((mapTwo Lists.drop (.refl _) e).eqTrans (.conjLeft old))
    ((mapOne Lists.size e).eqTrans (.conjRight old))

def distance (k : Nat) (g i d : Term n) :=
  Formula.imp (Inputs.passes (test k) (plus i d) g)
    (extendsBy (row g i).tape (row g (plus i d)).tape d)

def farther (ih : Proof Δ (distance k g i d)) :
    Proof Δ (distance k g i (.unary .succ d)) := by
  let P := Inputs.passes (test k) (plus i (.unary .succ d)) g
  have ok : Proof (P :: Δ) (Inputs.passes (test k) (.unary .succ (plus i d)) g) :=
    (mapTwo (Inputs.check _) (addSucc i d).symmEq (.refl _)).eqTrans assumeEq
  have old := Proof.impElim (PRA.under P ih) (Inputs.previous ok)
  exact .impIntro (endEq (tapeEq _ (addSucc _ _)) (oneMore old (read (Inputs.lastTest ok))))

def lengths (k : Nat) (g i d : Term n) : Proof Δ (distance k g i d) := by
  let A := distance k (rise g) (rise i) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,distance,Inputs.passes,Inputs.bad,extendsBy,row,pageAt,Env.get,plus,fst,snd,
        Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (endEq (tapeEq g (addZero i)) (.conjIntro (dropZero _) (addZero _).symmEq))
    · simp only [A,distance,Inputs.passes,Inputs.bad,extendsBy,row,pageAt,Env.get,plus,fst,snd,
        atSuccessor,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
        stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (farther (k := k) (g := rise g) (i := rise i) (d := .var 0) (.logical (.premise .zero)))
  simpa only [A,distance,Inputs.passes,Inputs.bad,extendsBy,row,pageAt,Env.get,plus,fst,snd,
    Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim d all

end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
