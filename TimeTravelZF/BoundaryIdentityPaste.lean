import TimeTravelZF.BoundaryIdentityBoard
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

namespace Picture
def tickAt (a : Term n) :
    Proof Δ (.eq (Return.tick a) (fst (snd (snd a)))) := by
  let ys : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact unaryComp .leftCode _ ys (unaryComp .rightCode .rightCode ys (.refl _))

def histAt (a : Term n) :
    Proof Δ (.eq (Return.history a) (snd (snd (snd (snd a))))) := by
  let ys : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact unaryComp .rightCode _ ys (unaryComp .rightCode _ ys
    (unaryComp .rightCode .rightCode ys (.refl _)))

def carried (k : Nat) (u q a : Term n) :
    let c := Term.binary (Machine.Trip.carry k) a (limits u q)
    Proof Δ (.conj (.eq (Return.tick c) (Return.tick a))
      (.eq (Return.history c) (translated k u (Return.history a)))) := by
  let ys := args a (limits u q)
  have src : Proof Δ (.eq (.app (.proj 0) ys) a) := .equation (.proj 0 ys)
  have bounds : Proof Δ (.eq (.app (.proj 1) ys) (pair (count u) (cap q))) := .equation (.proj 1 ys)
  have rest := unaryComp .rightCode _ ys src
  have tail := unaryComp .rightCode _ ys rest
  have info := unaryComp .rightCode _ ys tail
  let cost := leftCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ (.proj 0 : Program 2))))
  let lim := rightCode.apply₁ (.proj 1 : Program 2)
  have slots := binaryComp (Machine.Trip.slots k) _ _ ys
    ((unaryComp .rightCode _ ys info).eqTrans (histAt a).symmEq) (Target.left bounds)
  have detail := binaryComp .pairCode (ifLt cost lim cost lim) _ ys (.refl _) slots
  have val := binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys tail) detail
  have row := binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys rest) val
  have eq := binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys src) row
  have pairEq := rightField (rightField eq)
  exact .conjIntro ((tickAt _).eqTrans ((leftField pairEq).eqTrans (tickAt _).symmEq))
    ((histAt _).eqTrans (rightField (rightField pairEq)))

def keepRow (b q : Term n) (old : Proof Δ (recordAt k p u a)) :
    Proof Δ (recordAt k p (output k u b q) a) := by
  refine .conjIntro (.conjLeft old) (build ?_)
  intro P i lt
  have row := read (PRA.under P (.conjRight old)) lt
  have hx := Proof.conjLeft (.conjRight row)
  have hy := onLeft b q hx
  exact .conjIntro (.conjLeft row) (.conjIntro hy (Ledger.transitive
    (.conjRight (.conjRight row)) (Identity.intro hx hy (keep hx (leftOrdinary b q)))))

def copyRow (u q : Term n) (old : Proof Δ (recordAt k p b a)) :
    Proof Δ (recordAt k p (output k u b q) (.binary (Machine.Trip.carry k) a (limits u q))) := by
  have eq := carried (Δ := Δ) k u q a
  have time := Proof.conjLeft eq
  refine .conjIntro (replaceBound (.refl _) (mapOne .succ time.symmEq) (.conjLeft old))
    (movePage (mapTwo getDefault (.refl _) time.symmEq) (build ?_))
  intro P i lt
  have hist := PRA.under P (.conjRight eq)
  have len := (mapOne Lists.size hist).eqTrans (View.mappedSize _ _ _)
  have before := replaceBound len (.refl _) lt
  have row := read (PRA.under P (.conjRight old)) before
  have hx := Proof.conjLeft (.conjRight row)
  have hy := onRight u q hx
  have idx := (mapTwo getDefault hist (.refl i)).eqTrans (Inputs.value (savedSlot k u (Inputs.available before)))
  have moved := Identity.intro hx hy (copied u q hx)
  exact .conjIntro (.conjLeft row) (.conjIntro (replaceBound (.refl _) (mapOne .succ idx.symmEq) hy)
    (Ledger.transitive (.conjRight (.conjRight row)) (Ledger.transitive moved (Ledger.reflex _ idx.symmEq))))

def paste (q : Term n) (old : Proof Δ (all k p b)) (saved : Proof Δ (all k p u)) :
    Proof Δ (all k p (output k u b q)) := by
  refine collect ?_
  intro P a hit
  have src := changeMem (boardDots k u b q).symmEq hit
  refine Color.splitCat src ?_ ?_
  · exact keepRow b q (get (PRA.under _ (PRA.under P saved)) (Travel.Reindex.search assumeEq))
  · have back := Color.unmap (Machine.Trip.carry k) (fst b) (limits u q)
      (x := a) (Δ := mem (mapped (Machine.Trip.carry k) (fst b) (limits u q)) a :: P :: Δ) assumeEq
    exact change (.conjRight back) (copyRow u q (get (PRA.under _ (PRA.under P old))
      (Inputs.available (.conjLeft back))))

end Picture

def travel (guard : Return.Guards Δ k N p b x z s j a d u v w)
    (old : Proof Δ (state k p b)) :
    Proof Δ (state k p (output k u b (fields a d v j z))) :=
  .conjIntro (.conjIntro (tripCoherent guard old)
    (Picture.paste _ (.conjRight (.conjLeft old)) (.conjRight (page (.conjRight old) guard.past))))
    (.conjRight old)

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
