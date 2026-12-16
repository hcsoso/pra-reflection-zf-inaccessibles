import TimeTravelZF.LinkVaultShadowClash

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
open Source.Quote Library.Encode
variable {A B : F} {Γ : Ctx}
variable {zs shelf : Term n} {driver : Program 4}
def numberSeal (tag : Proof Δ (.eq (hd f) (.numeral 11)))
    (child : Proof Δ (valid (Library.Partial.Walk.opened q (lhs x)) c z)) :
    Proof Δ (valid (tagTerm 11 q) (envelope f x c) (node (tagTerm 11 q) z .zero)) := by
  have no (i : Nat) (h : 11 ≠ i) {R : Formula n} :
      Proof Δ (.imp (.eq (hd (tagTerm 11 q)) (.numeral i)) R) :=
    .impIntro (.absurd (.impElim (Anchor.distinct 11 i h)
      ((headEq _ _).symmEq.eqTrans assumeEq)))
  have out := change (mapTwo (Library.Partial.Walk.run false) (tailEq (.numeral 11) q).symmEq
    (.refl (lhs x))) child
  exact make (.conjIntro (tag.eqTrans (headEq _ _).symmEq)
    (.conjIntro (.conjIntro (no 6 (by decide)) (no 7 (by decide)))
      (.conjIntro (no 8 (by decide)) (.conjIntro (no 9 (by decide))
        (.conjIntro (no 10 (by decide)) (.impIntro (PRA.under _ out)))))))

def objectSeal (tag : Proof Δ (.eq (hd f) (.numeral 10)))
    (child : Proof Δ (valid q c z)) :
    Proof Δ (valid (tagTerm 10 q) (envelope f x c) (node (tagTerm 10 q) z .zero)) := by
  have no (i : Nat) (h : 10 ≠ i) {R : Formula n} :
      Proof Δ (.imp (.eq (hd (tagTerm 10 q)) (.numeral i)) R) :=
    .impIntro (.absurd (.impElim (Anchor.distinct 10 i h)
      ((headEq _ _).symmEq.eqTrans assumeEq)))
  have out := change (tailEq (.numeral 10) q).symmEq child
  exact make (.conjIntro (tag.eqTrans (headEq _ _).symmEq)
    (.conjIntro (.conjIntro (no 6 (by decide)) (no 7 (by decide)))
      (.conjIntro (no 8 (by decide)) (.conjIntro (no 9 (by decide))
        (.conjIntro (.impIntro (PRA.under _ out)) (no 11 (by decide)))))))

def instanceLabel (w ctx xs l j : Term n) (b : Num)
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.instN b))))) :
    let y := sent j (numArg w (val (num b)) ctx xs l)
    Proof Δ (.eq (numeric w (Exit.premise l))
      (Library.Partial.Walk.opened (Library.Partial.label w 1 A) (lhs y))) := by
  have out := numberOutput (Δ := Δ) w (val (num b)) ctx xs l j
  have data := (mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _)
  have key := (mapOne .leftCode data).eqTrans (pairFields.left _ _)
  exact (labelEq w prem).eqTrans ((Library.Partial.numberInstance A b key).eqTrans
    (Library.Partial.Walk.openedEq _ _ _).symmEq)
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
