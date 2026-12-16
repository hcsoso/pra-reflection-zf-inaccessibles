import TimeTravelZF.LinkVaultSpecialSupportCheckRow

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
def valid (N s log : Term n) := Entries.allAt inspect log (pair N (fst s))

def unpackSite (x : Term n) :
    Proof Δ (.eq (site (fst x) (fst (snd x)) (fst (snd (snd x))) (fst (snd (snd (snd x))))
      (snd (snd (snd (snd x))))) x) := by
  have step {a b : Term n} (e : Proof Δ (.eq a (snd b))) : Proof Δ (.eq (pair (fst b) a) b) :=
    (mapTwo .pairCode (.refl _) e).eqTrans (PairRange.allPairs _)
  exact step (step (step (PairRange.allPairs _)))

def unpackRow (x : Term n) :
    let y := snd x
    let z := snd y
    let id := fst z
    let w := snd z
    let e := fst w
    Proof Δ (.eq (Mixed.item (fst x) (fst y) (fst id) (fst (snd id)) (fst (snd (snd id)))
      (fst (snd (snd (snd id)))) (snd (snd (snd (snd id)))) (fst e) (fst (snd e))
      (fst (snd (snd e))) (snd (snd (snd e))) (snd w)) x) :=
  (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (unpackSite _) (.refl _)))).eqTrans (History.unpack x)

def extendRead (h : Proof Δ (demandAt N g u w b))
    (keep : ∀ {i a : Term n}, Proof Δ (Travel.slot g i a) → Proof Δ (Travel.slot log i a)) :
    Proof Δ (demandAt N log u w b) :=
  rebase h (keep (.conjLeft (.conjLeft h)))

def migrate (h : Proof Δ (condition N g u l w))
    (keep : ∀ {Γ : List (Formula n)} {i a : Term n},
      Proof Γ (Travel.slot g i a) → Proof Γ (Travel.slot log i a)) :
    Proof Δ (condition N log u l w) := by
  have src := Proof.impElim (PRA.under (.eq l .zero) h) assumeEq
  exact .impIntro (.conjIntro
    (.impIntro (extendRead (.impElim (PRA.under _ (.conjLeft src)) assumeEq) keep))
    (.conjIntro
      (.impIntro (extendRead (.impElim (PRA.under _ (.conjLeft (.conjRight src))) assumeEq) keep))
      (.impIntro (extendRead (.impElim (PRA.under _ (.conjRight (.conjRight src))) assumeEq) keep))))

def advance (old : Proof Δ (valid N s log))
    (keep : ∀ {Γ : List (Formula n)} {i a : Term n},
      Proof Γ (Travel.slot (fst s) i a) → Proof Γ (Travel.slot (fst t) i a)) :
    Proof Δ (valid N t log) := by
  refine Entries.move old ?_
  intro Γ x ok
  have e := unpackRow (Δ := Γ) x
  have h := decode ((mapTwo inspect e (.refl (pair N (fst s)))).eqTrans ok)
  exact (mapTwo inspect e.symmEq (.refl _)).eqTrans
    (encode _ _ _ _ _ _ _ _ _ (migrate h keep))

def draw (x k : Term n) (old : Proof Δ (valid N s log)) :
    Proof Δ (valid N (output N s x k) log) :=
  advance old (fun h => outputPage N x k h)

def trip (a d u v j z : Term n) (old : Proof Δ (valid N s log)) :
    Proof Δ (valid N (result s a d u v j z) log) :=
  advance old (fun h => (mapTwo Lists.lookup (pairFields.left _ _) (.refl _)).eqTrans h)

def fetch (old : Proof Δ (valid N s log)) (hit : Proof Δ (pointsTo log k f t r)) :
    Proof Δ (condition N (fst s) (Annotation.page t) (Annotation.left t) (Annotation.frame t)) :=
  decode (Entries.get old (.conjLeft (.conjRight hit)))
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
