import TimeTravelZF.CertificatePolicyRegister

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y z : Term n} {σ : Fin m → Term n}
variable {u v p : Program m}
open ArithmeticRow
variable {w : Term n} {slot : Slot 2}

def select (x y z : Term n) :=
  Term.ternary .ifZero (.binary .sub .one x)
    (.ternary .ifZero (.binary .sub (.numeral 2) x) z y) z

def same (x y : Term n) :=
  Term.ternary .ifZero (.binary .sub y x)
    (.ternary .ifZero (.binary .sub x y) .one .zero) .zero

def selection (hx : ArithmeticRow Δ (.eq (.app p σ) x))
    (hy : ArithmeticRow Δ (.eq (.app u σ) y)) (hz : ArithmeticRow Δ (.eq (.app v σ) z)) :
    ArithmeticRow Δ (.eq (.app (ifOne p u v) σ) (select x y z)) :=
  .ternaryApp .ifZero (.binaryApp .sub (.numeral σ 1) hx)
    (.ternaryApp .ifZero (.binaryApp .sub (.numeral σ 2) hx) hz hy) hz

def comparison (hx : ArithmeticRow Δ (.eq (.app u σ) x))
    (hy : ArithmeticRow Δ (.eq (.app v σ) y)) :
    ArithmeticRow Δ (.eq (.app (equalP u v) σ) (same x y)) :=
  .ternaryApp .ifZero (.binaryApp .sub hy hx)
    (.ternaryApp .ifZero (.binaryApp .sub hx hy) (.numeral σ 1) (.numeral σ 0)) (.numeral σ 0)

def chooseLaw (x y z w : Term n) :=
  Formula.imp (.eq w (select x y z))
    (.conj (.imp (.eq x .one) (.eq w y)) (.imp (Formula.eq x .one).neg (.eq w z)))

def equalLaw (x y w : Term n) :=
  Formula.imp (.eq w (same x y))
    (.conj (.imp (.eq x y) (.eq w .one)) (.imp (.eq w .one) (.eq x y)))

def chooseProof (x y z w : Term n) : Proof [] (chooseLaw x y z w) := by
  let f : Fin 3 → Term n := Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))
  let E := Formula.eq w (select x y z)
  let T := Formula.eq x .one
  have e : Proof [E] (.eq w (.app (ifOne (.proj 0) (.proj 1) (.proj 2)) f)) :=
    (Proof.logical (.premise .zero) : Proof [E] E).eqTrans
      (selection (.project f 0) (.project f 1) (.project f 2)).raw.symmEq
  refine .impIntro (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · exact (PRA.under T e).eqTrans (Orient.selectYes
      ((project f 0).raw.eqTrans (.logical (.premise .zero))) (project f 1).raw)
  · have no : Proof [T.neg,E] (Formula.eq (.app (.proj 0) f) .one).neg :=
      .impIntro (.impElim (.logical (.premise (.succ .zero)))
        ((project f 0).raw.symmEq.eqTrans (.logical (.premise .zero))))
    exact (PRA.under T.neg e).eqTrans (Orient.selectNo no (project f 2).raw)

def equalProof (x y w : Term n) : Proof [] (equalLaw x y w) := by
  let f : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  let E := Formula.eq w (same x y)
  let T := Formula.eq x y
  let R := Formula.eq w .one
  have e : Proof [E] (.eq w (.app (equalP (.proj 0) (.proj 1)) f)) :=
    (Proof.logical (.premise .zero) : Proof [E] E).eqTrans
      (comparison (.project f 0) (.project f 1)).raw.symmEq
  refine .impIntro (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · exact (PRA.under T e).eqTrans (Orient.equalYes
      ((project f 0).raw.eqTrans (.logical (.premise .zero))) (project f 1).raw)
  · refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
    exact .impElim (Orient.equalNo (project f 0).raw (project f 1).raw (.logical (.premise .zero)))
      ((PRA.under T.neg (PRA.under R e.symmEq)).eqTrans (.logical (.premise (.succ .zero))))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Gates
