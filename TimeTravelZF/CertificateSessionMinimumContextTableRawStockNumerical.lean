import TimeTravelZF.CertificateSessionMinimumContextTableRawStockShift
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


namespace Numerical
open Travel.Agreement Travel.Agreement.ProofTree Inputs.Archive.Links
open Number (val)
variable {p q l r u v c t : Term n}

def less (old : Proof Δ (Truth.checked w g p q)) (hit : Proof Δ (Travel.mem g (joinCode 7 a b))) :
    Proof Δ (Internal.lower (val w b) (.unary .succ (val w a))) :=
  Truth.readLt (Truth.change (Number.comparison w 7 (.inr rfl) a b) (Truth.select old hit).conjLeft)

def head (w d : Term n) : Proof Δ (.eq (val (Env.extended true w d) Row.var0) d) :=
  (Eval.variableEq _ _).eqTrans ((Env.readMap (Env.extendEq true w d).conjRight _).eqTrans
    (Env.first _ _))

def next (w d : Term n) :
    Proof Δ (.eq (val (Env.extended true w d) Calc.nextVar0) (.unary .succ d)) :=
  (Eval.succEq _ _).eqTrans (mapOne .succ (head _ _))

def sum (w d a : Term n) :
    Proof Δ (.eq (val (Env.extended true w d) (joinCode 3 (.unary liftNumber a) Calc.nextVar0))
      (Travel.plus (val w a) (.unary .succ d))) :=
  (Eval.addEq _ _ _).eqTrans (mapTwo .add (Raised.shifted w a d) (next _ _))

def eqTree (h : Proof Δ (.eq (val (Env.extended true w d) a) (val (Env.extended true w d) b))) :
    Proof Δ (Deep.ok (Calc.tree w (pair a b) d)) := by
  have e := Number.prove h
  exact Deep.witnessTree (leftField 4 _ _) e
    (Deep.leaf (by decide) (Truth.ofAtom (by decide) (.refl _) e))

def zero (h : Proof Δ (.eq (val w a) .zero)) :
    Proof Δ (Deep.ok (atom w (Calc.zeroTest a) Calc.unit)) :=
  Deep.leaf (by decide) (Truth.ofAtom (by decide) (.refl _)
    (Number.prove (h.eqTrans (Eval.zeroEq _ _).symmEq)))

def pred (h : Proof Δ (nonzeroTerm (val w a))) :
    Proof Δ (Deep.ok (Calc.tree w (pair (.unary liftNumber a) Calc.nextVar0) (Calc.predValue w a))) :=
  eqTree ((Raised.shifted _ _ _).eqTrans (((zeroCases _).impElim h).eqTrans
    ((mapOne .succ (mapOne .pred (Env.numberEq _ _).symmEq)).eqTrans (next _ _).symmEq)))

def gap (h : Proof Δ (Internal.lower (val w b) (.unary .succ (val w a)))) :
    Proof Δ (Deep.ok (Calc.tree w
      (pair (joinCode 3 (.unary liftNumber a) Calc.nextVar0) (.unary liftNumber b))
      (Calc.difference w a b))) := by
  have e := mapOne .pred (mapTwo .sub (Env.numberEq (Δ := Δ) w b) (Env.numberEq w a))
  exact eqTree ((sum _ _ _).eqTrans ((mapTwo .add (.refl _) (mapOne .succ e)).eqTrans
    ((toUpper h).eqTrans (Raised.shifted _ _ _).symmEq)))

def openBody (w f v : Term n) :
    Proof Δ (.eq (Truth.body (Partial.Walk.code w (tagTerm 11 f)) v)
      (Partial.Walk.code (Env.extended true w (lhs v)) f)) := by
  have e := Fusion.Form.strip (Δ := Δ) f w
  have z := (mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _)
  exact (mapTwo (Partial.Walk.run false) z (.refl _)).eqTrans
    ((Fusion.Form.start false _ _).eqTrans (Fusion.Form.openAt f w _))

def read (old : Proof Δ (Truth.checked w g p q)) (hit : Proof Δ (Travel.mem g (tagTerm 11 (Calc.gapBody a b)))) :
    Proof Δ (Deep.ok (atom w (joinCode 7 a b) Calc.unit)) := by
  let v := Inputs.pick g p (tagTerm 11 (Calc.gapBody a b))
  let d := lhs v
  let m := Env.extended true w d
  have hh := (Truth.select old hit).conjRight.impElim (headEq _ _)
  have e := Truth.change (openBody w (Calc.gapBody a b) v) hh
  have cmp := Truth.readEq (Truth.change (Number.comparison m 6 (.inl rfl) _ _) e)
  have out := (sum w d a).symmEq.eqTrans (cmp.eqTrans (Raised.shifted w b d))
  have bound := fitOfGap ((succAdd (val w a) d).eqTrans ((addSucc _ _).symmEq.eqTrans out))
  exact Deep.leaf (by decide) (Truth.ofAtom (by decide) (.refl _)
    (Truth.change (Number.comparison w 7 (.inr rfl) a b).symmEq (Truth.strict bound)))

def down (b : Term n) (lt : Proof Δ (Internal.lower (val w a) (.unary .succ (Row.level x)))) :
    Proof Δ (Deep.ok (Row.downTree w b a x)) := by
  let d := Row.level x
  let m := Env.extended true w d
  have bound := replaceBound (Raised.shifted w a d).symmEq (mapOne .succ (head w d).symmEq) lt
  have e := Truth.change (Number.comparison m 7 (.inr rfl) _ _).symmEq (Truth.strict bound)
  refine Deep.witnessTree (leftField 4 _ _) ?_ (Deep.combine
    (Deep.leaf (by decide) (Truth.ofAtom (by decide) (.refl _) e)) Deep.rowLeaf)
  exact Truth.change (Cert.Vault.Dynamic.conjunction true _ _ _).symmEq
    (.conjIntro (inactive (by decide)) (inactive (by decide)))

end Numerical
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
