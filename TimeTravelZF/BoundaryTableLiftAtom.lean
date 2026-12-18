import TimeTravelZF.BoundaryTableAlignedProof

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace TableLift
open ObjectLift
open TimeTravelZF.Inaccessible.Deduction.Permanent
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {σ τ : Nat → Nat}
open Track.Batch (changeRight baseAt)
open Cert.Vault.Correspondence (agreement)
open Joint (mask maskPush)
open NumericLift (rebuild terminal castLink pairEq)

def changeCert (e : Proof Δ (.eq k c)) (h : Proof Δ (Parametric.valid ByTable.testAt N p s log y f x c)) :
    Proof Δ (Parametric.valid ByTable.testAt N p s log y f x k) := by
  have kids := mapOne .rightCode (mapOne .pred e)
  have info := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (mapOne .leftCode (mapOne .pred e))))
  have stampEq := mapTwo .nodeCode
    (mapTwo .pairCode (.refl f) (mapTwo .pairCode (.refl x) (mapTwo .pairCode (.refl y) info)))
    (mapTwo .pairCode (mapOne .leftCode kids) (mapOne .rightCode kids))
  exact .conjIntro (e.eqTrans ((Proof.conjLeft h).eqTrans stampEq.symmEq))
    ((mapTwo (paramCourse (Parametric.step ByTable.testAt)) e (.refl _)).eqTrans (.conjRight h))

def castHead (ef : Proof Δ (.eq g f)) (ex : Proof Δ (.eq t x))
    (old : Proof Δ (Parametric.valid ByTable.testAt N p s log y f x (node (header f x y z) a b))) :
    Proof Δ (Parametric.valid ByTable.testAt N p s log y g t (node (header g t y z) a b)) :=
  changeCert (mapTwo .nodeCode
    (mapTwo .pairCode ef (mapTwo .pairCode ex (.refl _))) (.refl _))
    (Parametric.relabel (.refl _) ef.symmEq ex.symmEq old)

def changeBody (same : Proof Δ (compatible d h)) (link : Proof Δ (agreement y v d h))
    (tagged : Proof Δ (.eq (hd h) (.numeral 8)))
    (old : Proof Δ (ByTable.caller N p s log f x t r w m (tl d) y q))
    (live : Proof Δ (ObjectWalk.Joint.valid f (tl h) s m u)) :
    Proof Δ (ByTable.caller N p s log f x t r w m (tl h) v u) := by
  have A := Proof.conjRight old
  have num := Proof.impElim (Cert.Vault.Dynamic.deniedLink same link) tagged
  exact .conjIntro (.conjLeft old) (.conjIntro (Links.join (.conjLeft A) (Links.peel same tagged))
    (.conjIntro ((Proof.conjLeft (Proof.conjRight A)).eqTrans num.symmEq) live))

def leaf (data : Proof Δ (row ByTable.testAt (baseAt N p s log y (Env.obj y)) f x z))
    (other : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (Parametric.valid ByTable.testAt N p s log y f x (node (header f x y z) .zero .zero)) :=
  Parametric.make (.conjIntro data
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft other)) assumeEq)))
      (.conjIntro
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight other))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight other))) assumeEq))))))

def atomic (A : F) (h : Bindings Δ σ τ y v)
    (link : Proof Δ (agreement y v (val (form (A.rename σ))) (val (form (A.rename τ)))))
    (old : Proof Δ (Parametric.valid ByTable.testAt N p s log y (val (form (A.rename σ))) x c))
    (small : Proof Δ (Cert.terminalTag (val (form (A.rename τ))))) :
    let g := val (form (A.rename τ))
    Proof Δ (Parametric.valid ByTable.testAt N p s log v g x (node (header g x v (pointer c)) .zero .zero)) := by
  let P : Formula n := Formula.eq (hd (val (form (A.rename τ)))) (.numeral 8)
  have same := Links.join (Signature.reverse (Signature.objects (Δ := Δ) A σ)) (Signature.objects A τ)
  have tag : Proof (P :: Δ) P := assumeEq
  have before := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tag
  have prior := Proof.impElim (PRA.under P (ByTable.take (Parametric.active old))) before
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight prior))
  have whole := changeRight (tagShape before).symmEq (ObjectWalk.Reverse.negate body)
  have moved := Joint.neg (changeRight (tagShape tag) (ObjectLift.both A (h.under P) whole))
  exact leaf (ByTable.give (.impIntro (changeBody (PRA.under P same) (PRA.under P link)
    tag prior moved))) small
end TableLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
