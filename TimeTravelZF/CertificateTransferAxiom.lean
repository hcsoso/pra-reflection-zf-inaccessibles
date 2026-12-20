import TimeTravelZF.CertificateControllerUse

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Standard
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend expr)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}

def liftAmount (v : Stable Δ σ) (t : Term m) :
    Proof Δ (.eq (Maximal.liftBudget (expr (σ 0) t)) (expr (extend σ 0) (t.rename Fin.succ))) := by
  rw [underExpr]
  exact (Action.shiftTerm _ _).eqTrans (copyExpr .shift _ _ _ (v.shift 0 0 (by decide)) t)

def encodeMember (v : Stable Δ σ) (L : Language) (D : Family m) :
    Proof Δ (.eq (Maximal.memberAt L (expr (σ 0) D.budgetPred) (form (extend σ) D.property))
      (form (extend σ) (member L D))) := by
  have e := mapTwo .nodeCode (.refl .one) (mapTwo .nodeCode (.refl .one)
    (mapTwo .nodeCode (.refl (.numeral (program .succ)))
      (mapTwo .nodeCode (liftAmount v D.budgetPred) (.refl .zero))))
  have q := mapTwo .nodeCode (.refl .one) (mapTwo .nodeCode (.refl (.numeral 2))
    (mapTwo .nodeCode (.refl (.numeral (program L.legal)))
      (mapTwo .nodeCode e (.refl (cons Recover.fresh .zero)))))
  exact (Maximal.memberEq L _ _).eqTrans
    (pairMove 2 (pairMove 1 q Root.compactUnit.symmEq) (.refl _))

def encodeMore (v : Stable Δ σ) (L : Language) (D : Family m) :
    Proof Δ (.eq (Maximal.further L (expr (σ 0) D.budgetPred) (form (extend σ) D.property))
      (form (extend σ) (more L D))) := by
  have e := (mapTwo Shift.form (encodeMember v L D) (.refl .one)).eqTrans (skipEq v (member L D))
  have edge := pairMove 1
    (Proof.refl (Δ := Δ) (Root.application L.proper (Recover.ref .one) Recover.fresh))
    Root.compactUnit.symmEq
  exact (Maximal.furtherEq L _ _).eqTrans (mapTwo .nodeCode (.refl _) (pairMove 2 edge e))

def encodeAxiom (v : Stable Δ σ) (L : Language) (D : Family m) :
    Proof Δ (.eq (.binary (TI.build L) (expr (σ 0) D.budgetPred) (form (extend σ) D.property))
      (form σ (instanceFor L D))) := by
  have e := encodeMember v L D
  have h := pairMove 3 (encodeMore v L D) (.refl bottom)
  exact (Maximal.buildEq L _ _).eqTrans (pairMove 3 (mapTwo .nodeCode (.refl _) e)
    (mapTwo .nodeCode (.refl _) (pairMove 2 e h)))

def inductionRow (v : Admissible Δ σ w) (ctx : Proof Δ (envOk w g)) (L : Language)
    (D : Family m) : HistoryRow L Δ w g (form σ (instanceFor L D)) :=
  HistoryRow.cast ⟨_,Maximal.ti L ctx (Pattern.exprProof _ (v.valid 0) D.budgetPred)
    ((scope Δ).syntaxOk (e := extend σ) v.up D.property)⟩ (encodeAxiom v.stable L D)

end TimeTravelZF.Arithmetic.Certificate.Template.Standard
