import TimeTravelZF.BoundaryGenerateRow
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

def drawWord (k : Nat) (a v t : Term n) :=
  encode (drawnRow k (config a) (decode v) (fst (fst (fst t)))
    (snd (fst (fst t)))
    (fst (snd (fst t)))
    (snd (snd (fst t)))
    (fst (fst (snd t)))
    (snd (fst (snd t)))
    (fst (snd (snd t)))
    (fst (snd (snd (snd t))))
    (snd (snd (snd (snd t)))))

def pairWord (k : Nat) (a v t : Term n) :=
  encode (pairRow k (config a) (decode v) (fst (fst (fst t)))
    (snd (fst (fst t))) (fst (snd (fst t))) (snd (snd (fst t)))
    (fst (fst (snd t))) (snd (fst (snd t))))

def resetWord (k : Nat) (a v t : Term n) :=
  encode (resetRow k (config a) (decode v) (fst (fst t))
    (snd (fst t))
    (fst (snd t))
    (snd (snd (snd t))))

def tripWord (k : Nat) (v t H : Term n) :=
  encode (returned k (decode v) (fst (fst (fst t)))
    (snd (fst (fst t)))
    (fst (snd (fst t)))
    (snd (snd (fst t)))
    (fst (fst (snd t)))
    (snd (fst (snd t)))
    (fst (snd (snd t)))
    (fst (snd (snd (snd t)))) H)

def opcode (z : Term n) := fst z
def grade (z : Term n) := fst (snd z)
def raw (z : Term n) := snd (snd z)

def compute (k : Nat) (a v z : Term n) :=
  Term.ternary .ifZero (opcode z)
    (.ternary .ifZero (grade z) (drawWord k a v (raw z)) (pairWord k a v (raw z)))
    (.ternary .ifZero (.unary .pred (opcode z)) (resetWord k a v (raw z))
      (tripWord k v (raw z) (grade z)))

def updateCode (k : Nat) : Program 3 :=
  Inputs.Test.term (compute k (.var 0) (.var 1) (.var 2))

def triple (a v z : Term n) : Fin 3 → Term n :=
  Fin.cases a (Fin.cases v (Fin.cases z Fin.elim0))

set_option maxHeartbeats 1500000 in
theorem updateSubst (k : Nat) (a v z : Term n) :
    (compute k (.var 0) (.var 1) (.var 2)).subst (triple a v z) = compute k a v z := by
  simp only [compute,pairWord,pairRow,Series.logAt,Series.body,Series.stage,Series.flag,Series.tapeAt,Series.batchAt,roof,roofLabel,
    drawWord,resetWord,tripWord,opcode,raw,grade,encode,decode,config,
    drawnRow,resetRow,returned,chargedBody,Target.body,Target.pair,Permanent.tag,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Target.savedPage,addMove,Action.tag,
    Source.cell,firstTape,addr,Travel.fields,Merge.cap,Merge.output,Merge.image,remaining,
    Merge.translated,Merge.count,Travel.size,Return.credit,pair,fst,snd,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def updateEq (k : Nat) (a v z : Term n) :
    Proof Δ (.eq (.ternary (updateCode k) a v z) (compute k a v z)) := by
  rw [← updateSubst]
  exact Inputs.Test.termEq (triple a v z) _

def beginCode (k : Nat) : Program 1 :=
  (seed k).apply₂ .leftCode (leftCode.apply₁ .rightCode)

def stepCode (k : Nat) (policy : Program 3) : Program 3 :=
  (updateCode k).apply₃ (leftCode.apply₁ (.proj 2)) (.proj 1) policy

def stream (k : Nat) (policy : Program 3) : Program 2 :=
  .recNat (beginCode k) (stepCode k policy)

def word (k : Nat) (policy : Program 3) (g i : Term n) := Term.binary (stream k policy) i g
def choiceAt (k : Nat) (policy : Program 3) (g i : Term n) :=
  Term.ternary policy i (word k policy g i) g
def prior (g : Term n) := fst (snd g)

def zeroEq (k : Nat) (policy : Program 3) (g : Term n) :
    Proof Δ (.eq (word k policy g .zero) (.binary (seed k) (fst g) (prior g))) := by
  let ys : Fin 1 → Term n := Fin.cases g Fin.elim0
  exact (recBase g _ _).eqTrans (binaryComp (seed k) .leftCode _ ys (.refl _)
    (unaryComp .leftCode .rightCode ys (.refl _)))

def nextEq (k : Nat) (policy : Program 3) (g i : Term n) :
    Proof Δ (.eq (word k policy g (.unary .succ i))
      (.ternary (updateCode k) (fst g) (word k policy g i) (choiceAt k policy g i))) := by
  let ys := triple i (word k policy g i) g
  exact (recStep i g _ _).eqTrans (ternaryComp (updateCode k) _ (.proj 1) policy ys
    (unaryComp .leftCode (.proj 2) ys (.equation (.proj 2 ys))) (.equation (.proj 1 ys)) (.refl _))

end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
