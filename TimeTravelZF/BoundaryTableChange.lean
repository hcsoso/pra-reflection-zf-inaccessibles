import TimeTravelZF.BoundaryTableTransport
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree.Parametric
open Lowering
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt)
open Annotation (consEq)
variable {log : Term n}


namespace Transport
open Context (owner)
open Move (form proofAt)
variable {dst nextLog : Term n}
variable {op nextOp : Program 2}

/-- The certificate header and syntax are fixed. A change of row test,
    table, board or log requires local preservation at every packet and
    preservation of the reflexive edges used for object witnesses. -/
structure Change (op nextOp : Program 2) (N p s log q dst nextLog : Term n) where
  edge : ∀ {Γ : List (Formula n)} {x : Term n}, Proof Γ (agrees s x x) → Proof Γ (agrees dst x x)
  row : ∀ {Γ : List (Formula n)} {y f x z : Term n},
    Proof Γ (Inputs.row op (baseAt N p s log y (Env.obj y)) f x z) →
    Proof Γ (Inputs.row nextOp (baseAt N q dst nextLog y (Env.obj y)) f x z)

variable (D : Change op nextOp N p s log q dst nextLog)
include D

def Change.node (ih : Proof Δ (below op nextOp N p s log q dst nextLog c))
    (old : Proof Δ (valid op N p s log y f x c)) : Proof Δ (valid nextOp N q dst nextLog y f x c) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have src := Parametric.read old
  have pairCase := Proof.conjLeft (Proof.conjRight src)
  have binders := Proof.conjRight (Proof.conjRight src)
  refine changeCert shape (make (.conjIntro (D.row (.conjLeft src))
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have kids := Proof.impElim (PRA.under P pairCase) assumeEq
    exact .conjIntro (.conjLeft kids) (.conjIntro
      (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft (.conjRight kids)))
      (earlier (PRA.under P ih) (PRA.under P right) (.conjRight (.conjRight kids))))
  · let P := Formula.eq (hd f) (.numeral 10)
    have kid := Proof.impElim (PRA.under P (Proof.conjLeft binders)) assumeEq
    exact .conjIntro (.conjLeft kid) (.conjIntro (D.edge (.conjLeft (.conjRight kid)))
      (earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight kid))))
  · let P := Formula.eq (hd f) (.numeral 11)
    have kid := Proof.impElim (PRA.under P (Proof.conjRight binders)) assumeEq
    exact .conjIntro (.conjLeft kid) (earlier (PRA.under P ih) (PRA.under P left) (.conjRight kid))

def Change.advance (ih : Proof Δ (below op nextOp N p s log q dst nextLog i)) :
    Proof Δ (below op nextOp N p s log q dst nextLog (.unary .succ i)) := by
  let P := valid op N p s log (owner i) (form i) (proofAt i) i
  have law : Proof Δ (claim op nextOp N p s log q dst nextLog i) :=
    .impIntro (.conjRight (D.node (PRA.under P ih) (.logical (.premise .zero))))
  rw [← inst] at law
  exact (Inputs.yes ((testEq op nextOp _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free op nextOp)).give law))).eqTrans ih

end Transport
end ProofTree.Parametric
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
