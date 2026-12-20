import TimeTravelZF.CertificateRecoverConvert

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Root
open Program PRLogic PRA Scan Assembly Walk Coding
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Maximal (memberAt liftBudget)
variable {Δ : List (Formula 2)} {w x a c : Term 2}

def skipBudget (k : Nat) (w x : Term 2) :
    Proof Δ (.eq (Action.term .shift .one (liftBudget (Layout.amount k (RootCode.root w x 0))))
      (liftBudget (Layout.amount k (RootCode.root w x 1)))) :=
  (congr .shift .one (priceLift k w x 0)).eqTrans
    ((amountShift k w x 1 1 (by decide)).eqTrans (priceLift k w x 1).symmEq)

def skipUnit :
    Proof Δ (.eq (Action.term .shift .one (.numeral TI.unitCode)) (.numeral TI.unitCode)) := by
  have h := Standard.copyExpr (Δ := Δ) .shift .one (Standard.noSlots 0)
    (Standard.noSlots 0) (fun i => Fin.elim0 i) .one
  exact (congr .shift .one compactUnit.symmEq).eqTrans (h.eqTrans compactUnit)

variable (k : Nat) (w x : Term 2) (L : HistoryInduction.Language)

def skipLegal :
    Proof Δ (.eq (Action.form .shift .one
      (Maximal.admissible L (Layout.amount k (RootCode.root w x 0))))
      (Maximal.admissible L (Layout.amount k (RootCode.root w x 1)))) := by
  let r := Action.shift (n := 2)
  have y := (r.link (Δ := Δ) .one Recover.fresh .zero).eqTrans
    (mapTwo .nodeCode (shiftVar 0 1) (r.empty .one))
  have v := unary .shift (.numeral (program .succ)) (skipBudget (Δ := Δ) k w x)
  have z := (r.link .one _ _).eqTrans (mapTwo .nodeCode v y)
  exact (r.atom .one _ _).eqTrans
    (pairMove 1 (app r (.numeral 2) (.numeral (program L.legal)) z) skipUnit)

def skipMember (a : Term 2) :
    Proof Δ (.eq (.binary Shift.form (memberAt L (Layout.amount k (RootCode.root w x 0)) a) .one)
      (conj (Maximal.admissible L (Layout.amount k (RootCode.root w x 1)))
        (.binary Shift.form a .one))) :=
  (mapTwo Shift.form (Maximal.memberEq L _ _) (.refl .one)).eqTrans
    ((Action.connective .shift 1 (by decide) (by decide) .one _ _).eqTrans
      (pairMove 2 (skipLegal k w x L) (.refl _)))

def rawFurther (a : Term 2) :=
  Maximal.existsCode (conj (Maximal.edge L)
    (conj (rawLegal k w x 1 L.legal) (.binary Shift.form a .one)))

def convertFurther (G : Ambient Δ (.unary .succ w)) (ha : Proof Δ (well (.unary .succ w) a))
    (h : Row Δ (.unary .succ w) (G.tail 0) (rawFurther k w x L a)) :
    Row Δ (.unary .succ w) (G.tail 0)
      (Maximal.extension L (Layout.amount k (RootCode.root w x 0)) a) :=
  (convert k w x 1 L G (Maximal.edgeOk L w) (underExists ha) h).cast
    (mapTwo .nodeCode (.refl _) (pairMove 2 (.refl _) (skipMember k w x L a).symmEq))

end TimeTravelZF.Arithmetic.Certificate.Template.Root
