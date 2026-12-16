import TimeTravelZF.LinkVaultDynamicLiteral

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
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
open Library.Partial
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
def negative (src : Bool) (f w : Term n) :
    Proof Δ (.eq (.binary (Walk.run src) (neg f) w) (neg (.binary (Walk.run src) f w))) := by
  have room := Rename.initial (Δ := Δ) (neg f) w
  exact (Walk.start src _ _).eqTrans ((Walk.at8 src _ _ _ room).eqTrans
    (mapTwo .nodeCode (.refl _) (restart src (room.below (bodySmaller _ _)))))

def object (src : Bool) (f w : Term n) :
    Proof Δ (.eq (.binary (Walk.run src) (tagTerm 10 f) w)
      (tagTerm 10 (.binary (Walk.run src) f w))) := by
  have room := Rename.initial (Δ := Δ) (tagTerm 10 f) w
  exact (Walk.start src _ _).eqTrans ((Walk.at10 src _ _ _ room).eqTrans
    (mapTwo .nodeCode (.refl _) (restart src (room.below (bodySmaller _ _)))))

def conjunction (src : Bool) (a b w : Term n) :
    Proof Δ (.eq (.binary (Walk.run src) (joinCode 9 a b) w)
      (joinCode 9 (.binary (Walk.run src) a w) (.binary (Walk.run src) b w))) := by
  have room := Rename.initial (Δ := Δ) (joinCode 9 a b) w
  exact (Walk.start src _ _).eqTrans ((Walk.at9 src _ _ _ _ room).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (restart src (room.below (leftSmaller _ _ _))) (restart src (room.below (rightSmaller _ _ _))))))

def arithmetic (i : Nat) (hi : i = 6 ∨ i = 7) (a b w : Term n) :
    Proof Δ (.eq (Walk.code w (joinCode i a b))
      (joinCode i (tagTerm 0 (.binary numberAt w a)) (tagTerm 0 (.binary numberAt w b)))) := by
  have begin := Walk.beginAt (Δ := Δ) (joinCode i a b) (Env.nums w)
  exact (Walk.start true _ _).eqTrans ((Walk.terms true i hi _ _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      ((begin.apply true a).eqTrans (Number.literal _ _))
      ((begin.apply true b).eqTrans (Number.literal _ _)))))

def reveal {j : Nat} (tag : Proof Δ (.eq (hd f) (.numeral (j+1)))) :
    Proof Δ (.eq f (tagTerm (j+1) (tl f))) := by
  have live : Proof Δ (nonzeroTerm f) := by
    refine .impIntro (.impElim (.succNotZero (.numeral j)) ?_)
    exact (PRA.under _ tag.symmEq).eqTrans ((mapOne .leftCode
      ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero)
  exact (PairRange.nonempty live).symmEq.eqTrans (mapTwo .nodeCode tag (.refl _))

def peel (w : Term n) (tag : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (.eq (Walk.code w f) (neg (Walk.code w (tl f)))) :=
  (Frozen.codeEq (w := w) (v := w) (.refl _) (reveal (j := 7) tag)).eqTrans
    (negative true _ _)

def equation (w : Term n) (tag : Proof Δ (.eq (hd f) (.numeral 6))) :
    Proof Δ (.eq (Walk.code w f)
      (joinCode 6 (tagTerm 0 (.binary numberAt w (lhs f))) (tagTerm 0 (.binary numberAt w (rhs f))))) :=
  (Frozen.codeEq (w := w) (v := w) (.refl _) ((reveal (j := 5) tag).eqTrans
    (mapTwo .nodeCode (.refl _) (PairRange.allPairs _).symmEq))).eqTrans
    (arithmetic 6 (by decide) _ _ _)
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
