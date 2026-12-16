import TimeTravelZF.LinkVaultBookApply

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
namespace Rows
variable {q : Program 2}

def rewrite (eg : Proof Δ (.eq g h)) (ex : Proof Δ (.eq xs x)) (ea : Proof Δ (.eq a y))
    (old : Proof Δ (aligned q s g xs a)) : Proof Δ (aligned q s h x y) := by
  have len := mapOne Lists.size eg
  have first := (mapOne Lists.size ex.symmEq).eqTrans ((Proof.conjLeft old).eqTrans len)
  have second := (mapOne Lists.size ea.symmEq).eqTrans ((Proof.conjLeft (Proof.conjRight old)).eqTrans len)
  have pack := mapTwo .pairCode (Proof.refl (Δ := Δ) s) (mapTwo .pairCode eg (mapTwo .pairCode ex ea))
  exact .conjIntro first (.conjIntro second
    ((mapTwo (Inputs.check (Inputs.inspect q)) len.symmEq pack.symmEq).eqTrans (.conjRight (.conjRight old))))

def decompose (len : Proof Δ (.eq (size x) (size (push f ctx)))) :
    Proof Δ (.eq x (push (hd x) (tl x))) := by
  refine (PairRange.nonempty (.impIntro (.impElim (.succNotZero (size ctx)) ?_))).symmEq
  exact (PRA.under _ (sizeCons _ _).symmEq).eqTrans ((PRA.under _ len.symmEq).eqTrans
    ((mapOne Lists.size assumeEq).eqTrans sizeNil))

def tailLength (len : Proof Δ (.eq (size (push x xs)) (size (push f ctx)))) :
    Proof Δ (.eq (size xs) (size ctx)) :=
  (predSucc _).symmEq.eqTrans ((mapOne .pred ((sizeCons _ _).symmEq.eqTrans
    (len.eqTrans (sizeCons _ _)))).eqTrans (predSucc _))

def later (old : Proof Δ (aligned q s (push f ctx) (push x xs) (push t a)))
    (bound : Proof Δ (inRange ctx i)) : Proof Δ (atIndex q s ctx xs a i) :=
  Inputs.change (Env.next _ _ _) (Env.next _ _ _) (Env.next _ _ _)
    (atRow old (replaceBound (sizeCons _ _).symmEq (.refl _) (incBound bound)))

def tail (old : Proof Δ (aligned q s (push f ctx) (push x xs) (push t a))) :
    Proof Δ (aligned q s ctx xs a) :=
  Inputs.build (tailLength (.conjLeft old)) (tailLength (.conjLeft (.conjRight old)))
    (.impIntro (later (PRA.under _ old) assumeEq))
end Rows
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
