import TimeTravelZF.LinkVaultShadowRead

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
def expose (shape : Proof Δ (Cert.matchesAt f x c)) (ok : Proof Δ (valid q c z))
    (tag : Proof Δ (.eq (hd q) (.numeral 8))) :
    Proof Δ (.eq (tl q) (numeric (Annotation.frame (note c)) (sourceF (pointer c)))) :=
  .impElim (.conjLeft (.conjRight (.conjRight (read shape ok)))) tag

def negative (quoted : Proof Δ (.eq f (val (form A))))
    (shape : Proof Δ (Cert.matchesAt f x c)) (ok : Proof Δ (valid (numeric w f) c z)) :
    Proof Δ (row Frozen.test w f (note c) (pointer c)) := by
  let P := Formula.eq (hd f) (.numeral 8)
  refine Frozen.give (.impIntro ?_)
  have raw := Frozen.peel (w := w) A (PRA.under P quoted) assumeEq
  have tag := (mapOne .leftCode (mapOne .pred raw)).eqTrans (headEq _ _)
  have body := (mapOne .rightCode (mapOne .pred raw)).eqTrans (tailEq _ _)
  exact body.symmEq.eqTrans (expose (PRA.under P shape) (PRA.under P ok) tag)

def labelEq (w : Term n) (quoted : Proof Δ (.eq f (val (form A)))) :
    Proof Δ (.eq (numeric w f) (Library.Partial.label w 0 A)) :=
  (Frozen.codeEq (.refl _) quoted).eqTrans (Library.Partial.Walk.codeEq w A)

def equal (shape : Proof Δ (Cert.matchesAt f x c))
    (ok : Proof Δ (valid (joinCode 6 a b) c z)) : Proof Δ (.eq a b) := by
  have atSix := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (read shape ok)))
  have e := Proof.impElim atSix (headEq _ _)
  have data := tailEq (Δ := Δ) (.numeral 6) (pair a b)
  exact ((mapOne .leftCode data).eqTrans (pairFields.left _ _)).symmEq.eqTrans
    (e.eqTrans ((mapOne .rightCode data).eqTrans (pairFields.right _ _)))

def sound (quoted : Proof Δ (.eq f (val (form A))))
    (shape : Proof Δ (Cert.matchesAt f x c)) (ok : Proof Δ (valid (numeric w f) c z)) :
    Proof Δ (Library.Eval.holds w f) := by
  have facts : Library.Eval.Equations Δ [A] (Library.Eval.frame w) := by
    intro p b hit
    have same := List.mem_singleton.mp hit
    subst A
    have e := equal (a := Library.Partial.termLabel 0 w p) (b := Library.Partial.termLabel 0 w b)
      shape (change (labelEq w quoted) ok)
    exact (Library.Eval.frameEq _ _).symmEq.eqTrans
      ((Library.Partial.agreeValue e).eqTrans (Library.Eval.frameEq _ _))
  exact NumericRows.transfer quoted (NumericRows.entry _ facts (List.mem_cons_self ..))

def insert (old : Proof Δ (live w ctx a refs)) (quoted : Proof Δ (.eq f (val (form A))))
    (shape : Proof Δ (Cert.matchesAt f x c)) (ok : Proof Δ (valid (numeric w f) c z)) :
    Proof Δ (live w (push f ctx) (push (note c) a) (push (pointer c) refs)) :=
  .conjIntro (Library.Eval.addEntry (.conjLeft old) (sound quoted shape ok))
    (Inputs.extend (.conjRight old) (negative quoted shape ok))
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
