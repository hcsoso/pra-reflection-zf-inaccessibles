import TimeTravelZF.LinkVaultSpecialSupportReturn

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
def priorDot (N v k past : Term n) :=
  Travel.slot (fst past) (.unary .pred v)
    (point N (.unary .pred v) (.unary .pred k) .one)

def extra (N v k i past : Term n) :=
  Formula.conj (priorDot N v k past)
    (.conj (Internal.lower (.unary .pred v) (inc i))
      (mem (pageBelow past) (pair i (.unary .pred v))))

def paid (N pages u v k b i past : Term n) :=
  Formula.conj (stored N pages u v k b past)
    (.conj (Internal.lower (funds past) (.numeral 2))
      (.imp (.eq b .one) (extra N v k i past)))

def atKey (pages k : Term n) := Env.get pages (inc (inc k))

def read (N pages u v k b i : Term n) := paid N pages u v k b i (atKey pages k)

def model : Formula 8 :=
  paid (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

theorem simple : QuantifierFree model := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

theorem substPaid (N g u v k b i past : Term n) :
    model.subst (History.values N g u v k b i past) = paid N g u v k b i past := by
  simp only [model,History.values,paid,extra,priorDot,stored,inc,point,Grid.indices,Travel.dot,Travel.slot,Travel.width,Internal.lower,
    funds,pageBelow,mem,size,fst,snd,pair,Formula.subst,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,Term.subst_one,Term.numeral,Term.subst,Fin.cases_zero]
  rfl

def translate (ev : Proof Δ (.eq v a)) (ek : Proof Δ (.eq k d))
    (ei : Proof Δ (.eq i j)) (ep : Proof Δ (.eq past t))
    (h : Proof Δ (paid N g u v k b i past)) : Proof Δ (paid N g u a d b j t) := by
  rw [← substPaid] at h ⊢
  exact Annotation.transport simple (consEq (.refl _) (consEq (.refl _) (consEq (.refl _)
    (consEq ev (consEq ek (consEq (.refl _) (consEq ei (consEq ep (fun q => Fin.elim0 q))))))))) h

def canonical (h : Proof Δ (paid N g u v k b i past)) : Proof Δ (read N g u v k b i) :=
  translate (.refl _) (.refl _) (.refl _) (Inputs.value (.conjLeft (.conjLeft h))).symmEq h

def rebase (h : Proof Δ (read N g u v k b i))
    (slot : Proof Δ (Travel.slot log (inc (inc k)) (atKey g k))) :
    Proof Δ (read N log u v k b i) :=
  canonical (.conjIntro (updatePages (.conjLeft h) slot) (.conjRight h))

def refit (ev : Proof Δ (.eq v a)) (ek : Proof Δ (.eq k d)) (ei : Proof Δ (.eq i j))
    (h : Proof Δ (read N g u v k b i)) : Proof Δ (read N g u a d b j) :=
  canonical (translate ev ek ei (.refl _) h)
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
