import TimeTravelZF.LinkVaultSpecialSupportCheckSourceGrade

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
namespace Origin
variable {labels shelf zs : Term n}
def admit (w v : Term n) (m : Nat)
    (ok : Proof Δ (fact N labels f (.numeral m) c (Env.obj w) k)) :
    Proof Δ (check N labels f .zero (Env.saved w v (pair (tagTerm m c) k))
      .zero .zero .zero .zero) := by
  have obj := Env.saveEq (Δ := Δ) w v (pair (tagTerm m c) k)
  have ps := (mapOne .rightCode (mapOne .pred (.conjLeft obj))).eqTrans (tailEq _ _)
  have body := (mapOne .rightCode (mapOne .pred (savedKind (Δ := Δ) w v (tagTerm m c) k))).eqTrans (tailEq _ _)
  refine .impIntro (PRA.under _ (.conjIntro
    (.conjIntro (.refl _) (.conjIntro (.refl _) (.conjIntro (.refl _) (.refl _)))) ?_))
  rw [← substFact] at ok ⊢
  exact Annotation.transport simple (consEq (.refl _) (consEq (.refl _) (consEq (.refl _)
    (consEq (savedTag _ _ _ _ _).symmEq (consEq body.symmEq (consEq ps.symmEq
      (consEq (savedKey _ _ _ _).symmEq (fun q => Fin.elim0 q)))))))) ok

def leftFact (paid : Proof Δ (Internal.lower N (required (leftHole c))))
    (credit : Proof Δ (Internal.lower N (charge c)))
    (slot : Proof Δ (Travel.slot labels k (label c x))) :
    Proof Δ (fact N labels (leftHole c) (.numeral 3) c x k) :=
  .conjIntro paid (.conjIntro
    (.impIntro (PRA.under _ (.conjIntro (.refl _) (.conjIntro credit slot))))
    (.conjIntro (off (m := 3) (.refl _) (by decide)) (off (m := 3) (.refl _) (by decide))))

def rightFact (paid : Proof Δ (Internal.lower N (required (rightHole c))))
    (credit : Proof Δ (Internal.lower N (charge c)))
    (slot : Proof Δ (Travel.slot labels k (label c x))) :
    Proof Δ (fact N labels (rightHole c) (.numeral 4) c x k) :=
  .conjIntro paid (.conjIntro (off (m := 4) (.refl _) (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (.refl _) (.conjIntro credit slot))))
      (off (m := 4) (.refl _) (by decide))))

def colEq (a c : Term n) :
    Proof Δ (.eq (colHole (fst (pair a c)) (snd (pair a c))) (colHole a c)) := by
  have one := mapTwo .nodeCode (Proof.refl (Δ := Δ) (.numeral 1)) (mapTwo .pairCode (.refl .zero)
    (mapTwo .add (pairFields.left a c) (.refl (.numeral 2))))
  have d := mapOne (Δ := Δ) (TriggerKeys.matrix TriggerKeys.swapFirst) (pairFields.right a c)
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .pairCode one
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) d)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
        (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) d))))))))

def collectionFact (labels x k : Term n) (paid : Proof Δ (Internal.lower N (required (colHole a c))))
    (credit : Proof Δ (Internal.lower N (charge c))) :
    Proof Δ (fact N labels (colHole a c) (.numeral 5) (pair a c) x k) := by
  have eq := mapOne (Δ := Δ) .succ (mapOne .succ (mapOne .succ (mapOne gradeCode
    (mapOne TriggerKeys.embedCode (pairFields.right a c)))))
  exact .conjIntro paid (.conjIntro (off (m := 5) (.refl _) (by decide))
    (.conjIntro (off (m := 5) (.refl _) (by decide)) (.impIntro
      (PRA.under _ (.conjIntro (colEq a c).symmEq (replaceBound (.refl _) eq.symmEq credit))))))
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
