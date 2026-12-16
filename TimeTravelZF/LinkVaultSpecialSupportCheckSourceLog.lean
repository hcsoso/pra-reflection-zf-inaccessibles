import TimeTravelZF.LinkVaultSpecialSupportCheckSourceRow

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
def valid (N labels log : Term n) := Entries.allAt inspect log (pair N labels)

def advance (old : Proof Δ (valid N labels log))
    (keep : ∀ {Γ : List (Formula n)} {i a : Term n},
      Proof Γ (Travel.slot labels i a) → Proof Γ (Travel.slot g i a)) :
    Proof Δ (valid N g log) := by
  refine Entries.move old ?_
  intro Γ x ok
  have e := Check.unpackRow (Δ := Γ) x
  have h := decode ((mapTwo inspect e (.refl (pair N labels))).eqTrans ok)
  refine (mapTwo inspect e.symmEq (.refl _)).eqTrans (encode _ _ _ _ _ (.impIntro ?_))
  have src := Proof.impElim (PRA.under _ h) assumeEq
  have hs := Proof.conjRight src
  refine .conjIntro (.conjLeft src) (.conjIntro (.conjLeft hs)
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjRight (.conjRight (.conjRight hs))))))
  · have a := Proof.impElim (PRA.under _ (.conjLeft (.conjRight hs))) assumeEq
    exact .conjIntro (.conjLeft a) (.conjIntro (.conjLeft (.conjRight a))
      (keep (.conjRight (.conjRight a))))
  · have a := Proof.impElim (PRA.under _ (.conjLeft (.conjRight (.conjRight hs)))) assumeEq
    exact .conjIntro (.conjLeft a) (.conjIntro (.conjLeft (.conjRight a))
      (keep (.conjRight (.conjRight a))))

def record (s x : Term n) (old : Proof Δ (valid N labels log))
    (h : Proof Δ (check N labels f .zero w .zero .zero .zero .zero)) :
    Proof Δ (valid N labels (Mixed.after N s x log f w)) :=
  Entries.append old (encode _ _ _ _ _ h)

def cut (s g pc w xs a refs : Term n) (old : Proof Δ (valid N labels log))
    (ok : Proof Δ (provesAt Library.rule l (push f ctx))) :
    Proof Δ (valid N labels (Links.add N s g f ctx pc w xs l a refs log)) :=
  Entries.append old (encode _ _ _ _ _
    (.impIntro (.absurd (.impElim (PRA.under _ (Special.checked ok)) assumeEq))))

def fetch (old : Proof Δ (valid N labels log)) (hit : Proof Δ (pointsTo log k f t r))
    (addr : Proof Δ (.eq (Annotation.left t) .zero)) :
    Proof Δ (.conj (emptyData (context r) (Annotation.deps t) (notes r) (children r))
      (fact N labels (sourceF r) (which (Annotation.frame t)) (Scope.bodyOf (Annotation.frame t))
        (Scope.argsOf (Annotation.frame t)) (Exit.key (Annotation.frame t)))) :=
  .impElim (decode (Entries.get old (.conjLeft (.conjRight hit)))) addr
end Origin
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
