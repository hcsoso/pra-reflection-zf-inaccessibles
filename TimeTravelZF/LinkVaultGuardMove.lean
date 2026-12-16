import TimeTravelZF.LinkVaultGuardCut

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
def valueEq (eq : Proof Δ (.eq (Env.nums v) (Env.nums w))) (t : Term n) :
    Proof Δ (.eq (.binary numberAt v t) (.binary numberAt w t)) :=
  (Env.numberEq _ _).eqTrans ((mapTwo numberValue (.refl _) eq).eqTrans (Env.numberEq _ _).symmEq)

def moveEntry (eq : Proof Δ (.eq (Env.nums v) (Env.nums w)))
    (ok : Proof Δ (row Library.Eval.test w f x t)) : Proof Δ (row Library.Eval.test v f x t) :=
  Library.Eval.give _ _ (.impIntro ((PRA.under _ (valueEq eq (lhs f))).eqTrans
    ((Proof.impElim (PRA.under _ (Library.Eval.take ok)) assumeEq).eqTrans
      (PRA.under _ (valueEq eq (rhs f)).symmEq))))

def moveSound (eq : Proof Δ (.eq (Env.nums v) (Env.nums w)))
    (ok : Proof Δ (Library.Eval.sound w ctx)) : Proof Δ (Library.Eval.sound v ctx) :=
  Inputs.build (.refl _) (.refl _)
    (.impIntro (moveEntry (PRA.under _ eq) (atRow (PRA.under _ ok) assumeEq)))

def branch (pc : Term n) (old : Proof Δ (live w ctx a refs)) :
    Proof Δ (live (Exit.branch pc w) ctx a refs) :=
  .conjIntro (moveSound (branchNumbers _ _) (.conjLeft old))
    (moveRows (branchNumbers _ _) (.conjRight old))

def recover (old : Proof Δ (saved log)) (hit : Proof Δ (pointsTo log k f t r)) :
    Proof Δ (live (Exit.branch (counter t) (Annotation.frame t)) (context r) (notes r) (children r)) :=
  branch _ (fetch old hit)

def carry (b u : Term n) (same : Proof Δ (compatible f h))
    (ok : Proof Δ (row test w f t r))
    (link : Proof Δ (.imp (.eq (hd h) (.numeral 8)) (agreement v w (tl h) (tl f)))) :
    Proof Δ (row test v h (moved b u t) r) := by
  let P := Formula.eq (hd h) (.numeral 8)
  have frame : Proof Δ (.eq (Annotation.frame (moved b u t)) (Annotation.frame t)) :=
    frameEq _ _ _ _ _ _ _ _ _ _ _
  have e := codeEq (mapOne .rightCode (mapOne bindings frame.symmEq)) (.refl (sourceF r))
  refine give (.impIntro ?_)
  have tag := (PRA.under P (Proof.conjLeft (weak same))).eqTrans assumeEq
  have prev := Proof.impElim (PRA.under P (take ok)) tag
  exact (Proof.impElim (PRA.under P link) assumeEq).eqTrans (prev.eqTrans (PRA.under P e))
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
