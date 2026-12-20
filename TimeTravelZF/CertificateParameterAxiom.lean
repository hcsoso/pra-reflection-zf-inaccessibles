import TimeTravelZF.CertificateParameterStatic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

def liftAmount (v : Stable Δ σ) (t : Term m) :
    Proof Δ (.eq (Maximal.liftBudget (slot.expr (σ 0) t)) (slot.expr (extend σ 0) (t.rename Fin.succ))) := by
  rw [slot.underExpr]
  exact (Action.shiftTerm _ _).eqTrans (slot.copyExpr .shift _ _ _ (v.shift 0 0 (by decide)) t)

def encodeMember (v : Stable Δ σ) (L : Language) (u : slot.Compatible L) (D : Family m) :
    Proof Δ (.eq (Maximal.memberAt L (slot.expr (σ 0) D.budgetPred) (slot.form (extend σ) D.property))
      (slot.form (extend σ) (member L D))) := by
  have e := mapTwo .nodeCode (.refl .one) (mapTwo .nodeCode (.refl .one)
    (mapTwo .nodeCode (.refl (.numeral (program .succ)))
      (mapTwo .nodeCode (slot.liftAmount v D.budgetPred) (.refl .zero))))
  have q := mapTwo .nodeCode (.refl .one) (mapTwo .nodeCode (.refl (.numeral 2))
    (mapTwo .nodeCode (slot.unaffected L.legal u.1)
      (mapTwo .nodeCode e (.refl (cons Recover.fresh .zero)))))
  exact (Maximal.memberEq L _ _).eqTrans
    (pairMove 2 (pairMove 1 q Root.compactUnit.symmEq) (.refl _))

def encodeMore (v : Stable Δ σ) (L : Language) (u : slot.Compatible L) (D : Family m) :
    Proof Δ (.eq (Maximal.further L (slot.expr (σ 0) D.budgetPred) (slot.form (extend σ) D.property))
      (slot.form (extend σ) (more L D))) := by
  have e := (mapTwo Shift.form (slot.encodeMember v L u D) (.refl .one)).eqTrans (slot.skipEq v (member L D))
  have edge := pairMove 1
    (mapTwo .nodeCode (.refl .one) (mapTwo .nodeCode (.refl (.numeral 2))
      (mapTwo .nodeCode (slot.unaffected (Δ := Δ) L.proper u.2)
        (.refl (cons (Recover.ref .one) (cons Recover.fresh .zero))))))
    Root.compactUnit.symmEq
  exact (Maximal.furtherEq L _ _).eqTrans (mapTwo .nodeCode (.refl _) (pairMove 2 edge e))

def encodeAxiom (v : Stable Δ σ) (L : Language) (u : slot.Compatible L) (D : Family m) :
    Proof Δ (.eq (.binary (TI.build L) (slot.expr (σ 0) D.budgetPred) (slot.form (extend σ) D.property))
      (slot.form σ (instanceFor L D))) := by
  have e := slot.encodeMember v L u D
  have h := pairMove 3 (slot.encodeMore v L u D) (.refl bottom)
  exact (Maximal.buildEq L _ _).eqTrans (pairMove 3 (mapTwo .nodeCode (.refl _) e)
    (mapTwo .nodeCode (.refl _) (pairMove 2 e h)))

def inductionRow (ok : slot.Good Δ) (v : Admissible Δ σ w) (ctx : Proof Δ (envOk w g)) (L : Language)
    (u : slot.Compatible L) (D : Family m) : HistoryRow L Δ w g (slot.form σ (instanceFor L D)) :=
  HistoryRow.cast ⟨_,Maximal.ti L ctx (slot.exprOk ok _ (v.valid 0) D.budgetPred)
    ((slot.scope ok).syntaxOk (e := extend σ) v.up D.property)⟩ (slot.encodeAxiom v.stable L u D)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
