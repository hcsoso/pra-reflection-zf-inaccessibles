import TimeTravelZF.LinkVaultBookUnpack

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Signature
open Library.Encode Source.Quote
variable {q q' : Program 2} {a' b' : Term n}

def reverse (h : Proof Δ (compatible a b)) : Proof Δ (compatible b a) :=
  .conjIntro (Proof.conjLeft h).symmEq (Proof.conjRight h).symmEq

def quoted (p : Builds Δ q a) (r : Builds Δ q' b) (h : Proof Δ (compatible a b)) :
    Proof Δ (compatible (val q) (val q')) :=
  Links.join (formulaEq p) (Links.join h (formulaEq r.symmEq))

def fixedAtom (j : Nat) (lo : j ≤ 7) (p q : Program 2) :
    Proof Δ (compatible (val (fixed j p)) (val (fixed j q))) := by
  have small := Raise.numeralLe (Δ := Δ) j 7 lo
  have l := headEq (Δ := Δ) (.numeral j) (val p)
  have r := headEq (Δ := Δ) (.numeral j) (val q)
  have left := atom (replaceBound (.refl _) l.symmEq small)
  have right := atom (replaceBound (.refl _) r.symmEq small)
  exact quoted (Library.Encode.tag j (ident p)) (Library.Encode.tag j (ident q))
    (.conjIntro ((Proof.conjLeft left).eqTrans ((mapTwo .nodeCode (l.eqTrans r.symmEq)
      (.refl _)).eqTrans (Proof.conjLeft right).symmEq))
      ((Proof.conjRight left).eqTrans (Proof.conjRight right).symmEq))

def fixedNeg (h : Proof Δ (compatible (val q) (val q'))) :
    Proof Δ (compatible (val (fixed 8 q)) (val (fixed 8 q'))) :=
  quoted (Library.Encode.tag 8 (ident q)) (Library.Encode.tag 8 (ident q')) (negate h)

def fixedJoin {u v : Program 2} (l : Proof Δ (compatible (val q) (val q')))
    (r : Proof Δ (compatible (val u) (val v))) :
    Proof Δ (compatible (val (fixed 9 (mk q u))) (val (fixed 9 (mk q' v)))) :=
  quoted (Library.Encode.tag 9 (Library.Encode.join (ident q) (ident u)))
    (Library.Encode.tag 9 (Library.Encode.join (ident q') (ident v))) (both l r)

def fixedBind (j : Nat) (hi : 10 ≤ j) (h : Proof Δ (compatible (val q) (val q'))) :
    Proof Δ (compatible (val (fixed j q)) (val (fixed j q'))) :=
  quoted (Library.Encode.tag j (ident q)) (Library.Encode.tag j (ident q'))
    (bind (Raise.numeralLe 10 j hi) h)
end Signature

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
