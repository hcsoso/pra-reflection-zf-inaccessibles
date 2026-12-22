import TimeTravelZF.CertificateSessionMinimumContextTableRawStockNumber
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
open Program PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering TreeScan.Library
open TreeScan.Travel TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {x y z w a b d g : Term n}
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
set_option pp.maxSteps 130
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan

namespace Number
open Partial (protectSlot zeroSlot request)

def code := Descent.normalize (Test.code (law (.var 0) (.var 1)))
theorem sub (x w : Term n) :
    (law (.var 0) (.var 1)).subst (slots x w) = law x w := by
  simp only [law,Partial.request,Eval.atCode,tagTerm,Formula.subst,Term.subst_binary,Term.subst,
    Pattern.substNum]
  rfl

def give (h : Proof Δ (law x w)) : Proof Δ (Prefix.holds code x w) := by
  rw [← sub] at h
  exact Descent.give ((Test.correct _ (.eq _ _)).give h)
def take (h : Proof Δ (Prefix.holds code x w)) : Proof Δ (law x w) := by
  rw [← sub]
  exact (Test.correct _ (.eq _ _)).take (Descent.take h)

def transfer (e : Proof Δ (.eq x y)) (h : Proof Δ (law x w)) : Proof Δ (law y w) :=
  (mapTwo Partial.closeCode e.symmEq (.refl _)).eqTrans (h.eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo numberValue e (.refl _))))

def live (p : Proof Δ (.eq (hd x) (.unary .succ d))) : Proof Δ (nonzeroTerm x) := by
  refine .impIntro (.impElim (.succNotZero _) ((PRA.under _ p.symmEq).eqTrans ?_))
  exact (mapOne .leftCode ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero

def next (e : Proof Δ (.eq (hd x) (.numeral 2))) (h : Proof Δ (Prefix.below code x w)) :
    Proof Δ (law x w) := by
  have a := PairRange.nonempty (live e)
  have l := Prefix.get code h (replaceBound a (.refl _) (bodySmaller _ _))
  exact transfer ((mapTwo .nodeCode e.symmEq (.refl _)).eqTrans a) (succ (take l))

def sides (e : Proof Δ (.eq (hd x) (.unary .succ d))) (h : Proof Δ (Prefix.below code x w)) :
    Proof Δ (.conj (law (lhs x) w) (law (rhs x) w)) := by
  have a := TreeScan.rebuild (live e)
  exact .conjIntro (take (Prefix.get code h (replaceBound a (.refl _) (leftSmaller _ _ _))))
    (take (Prefix.get code h (replaceBound a (.refl _) (rightSmaller _ _ _))))

def raise (h : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (.unary .succ x) (.unary .succ y)) :=
  withinOf ((succAdd _ _).eqTrans (mapOne .succ h))

def step : Prefix.Step code := by
  intro n Γ x w h
  apply give
  refine casesOf (zeroCases (hd x)) (variableAt w assumeEq) ?_
  let a := Term.unary .pred (hd x)
  have e : Proof (Formula.eq (hd x) (.unary .succ a) :: Γ) (.eq (hd x) (.unary .succ a)) := assumeEq
  refine casesOf (zeroCases a) ?_ ?_
  · have i := (PRA.under (.eq a .zero) e).eqTrans (mapOne .succ assumeEq)
    exact transfer ((mapTwo .nodeCode i.symmEq (.refl _)).eqTrans (PairRange.nonempty (live i))) (zero _ _)
  let b := Term.unary .pred a
  have f := (PRA.under (.eq a (.unary .succ b)) e).eqTrans (mapOne .succ assumeEq)
  have h₂ := PRA.under (.eq a (.unary .succ b)) (PRA.under (.eq (hd x) (.unary .succ a)) h)
  refine casesOf (zeroCases b) ?_ ?_
  · exact next ((PRA.under _ f).eqTrans (mapOne .succ (mapOne .succ assumeEq))) (PRA.under _ h₂)
  let c := Term.unary .pred b
  have g := (PRA.under (.eq b (.unary .succ c)) f).eqTrans (mapOne .succ (mapOne .succ assumeEq))
  have h₃ := PRA.under (.eq b (.unary .succ c)) h₂
  have v := sides g h₃
  have pair := TreeScan.rebuild (live g)
  refine casesOf (zeroCases c) ?_ ?_
  · have k := (PRA.under (.eq c .zero) g).eqTrans (mapOne .succ (mapOne .succ (mapOne .succ assumeEq)))
    exact transfer ((mapTwo .nodeCode k.symmEq (.refl _)).eqTrans (PRA.under _ pair))
      (PRA.under _ (plus v.conjLeft v.conjRight))
  · have k := (PRA.under (.eq c (.unary .succ (.unary .pred c))) g).eqTrans
      (mapOne .succ (mapOne .succ (mapOne .succ assumeEq)))
    exact transfer ((mapTwo .nodeCode k.symmEq (.refl _)).eqTrans (PRA.under _ pair))
      (times (raise (raise (raise (raise (withinOf ((addComm .zero _).eqTrans (addZero _)))))))
        (PRA.under _ v.conjLeft) (PRA.under _ v.conjRight))

def known (w x : Term n) :
    Proof Δ (.eq (Partial.project 0 w x) (tagTerm 0 (.binary numberAt w x))) :=
  (take (Prefix.run code step x (Env.nums w))).eqTrans
    (mapTwo .nodeCode (.refl _) (Env.numberEq _ _).symmEq)

open Partial.Walk
def val (w x : Term n) := Eval.atCode x (Env.nums w)
def closed (a b : Term n) :
    Proof Δ (.eq (Partial.Walk.result true a b (Rename.key b (Env.nums w))) (Truth.literal (val w a))) :=
  ((beginAt b (Env.nums w)).apply true a).eqTrans
    ((known w a).eqTrans (mapTwo .nodeCode (.refl _) (Env.numberEq _ _)))

def comparison (w : Term n) (i : Nat) (hi : i = 6 ∨ i = 7) (a b : Term n) :
    Proof Δ (.eq (Partial.Walk.code w (joinCode i a b)) (Truth.cmp i (val w a) (val w b))) := by
  let t := joinCode i a b
  exact (start true t (Env.nums w)).eqTrans ((terms true i hi a b t _).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (closed _ _) (closed _ _))))

def level (w a b : Term n) :
    Proof Δ (.eq (Ledger.Facts.level w (joinCode 5 a b)) (val w a)) := by
  let t := joinCode 5 a b
  let u := Rename.key t (Env.nums w)
  have p := data (Δ := Δ) true 5 (pair a b) t u
  have r := (unaryComp .leftCode _ _ p).eqTrans (pairFields.left _ _)
  have e := (start true t (Env.nums w)).eqTrans ((rowEq true _ t u r).eqTrans
    (mapTwo .nodeCode (.refl _) (closed _ _)))
  have l := (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
  exact (mapOne .rightCode (mapOne .pred l)).eqTrans (tailEq _ _)

def read (h : Proof Δ (Truth.checked w g x y)) (hit : Proof Δ (Travel.mem g (joinCode 6 a b))) :
    Proof Δ (.eq (val w a) (val w b)) :=
  Truth.readEq (Truth.change (comparison w 6 (.inl rfl) a b) (Truth.select h hit).conjLeft)

def prove (h : Proof Δ (.eq (val w a) (val w b))) : Proof Δ (Truth.holds w (joinCode 6 a b)) :=
  Truth.change (comparison w 6 (.inl rfl) a b).symmEq (Truth.equal h)

end Number
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
