import TimeTravelZF.LinkVaultBank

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
def roofKey (x : Term n) :
    Proof Δ (.eq (.unary (Separate.Leaf.roofKeys.head (by decide)) x)
      (neg (Multi.commonTarget (fst x) (snd x)))) := by
  let ys : Fin 1 → Term n := Fin.cases x Fin.elim0
  have z := numeralEquation (Δ := Δ) ys 0
  have path : ∀ q : Program 1, Proof Δ (.eq
      (.app (Separate.Leaf.rel 2 (succ.apply₁ q) (constNat 1 0)) ys)
      (Multi.path (.app q ys))) := by
    intro q
    have e := (addSucc (Δ := Δ) (.app q ys) .zero).eqTrans (mapOne .succ (addZero _))
    exact Separate.Leaf.tag 2 ((unaryComp .succ q ys (.refl _)).eqTrans e.symmEq) z
  exact fixedEq 8 (fixedEq 10 (Separate.Leaf.tag 9 (fixedEq 3 z)
    (Separate.Leaf.tag 9 (path .leftCode) (path .rightCode))))

def roofFacts (en : Proof Δ (enabled (Separate.Leaf.rule 17 Separate.Leaf.roofKeys)
    Replace.scanner x ctx)) :
    let a := fst (argument x)
    let b := snd (argument x)
    Proof Δ (.conj (.eq x (Funding.terminal 17 (pair a b) ctx))
      (mem ctx (neg (Multi.commonTarget a b)))) := by
  have info := Separate.Leaf.elim en
  have e := (PairRange.allPairs (Δ := Δ) (argument x)).symmEq
  have cell := (Proof.conjLeft info).eqTrans (mapTwo .nodeCode (mapTwo .pairCode (.refl .zero)
    (mapTwo .pairCode (mapTwo .nodeCode (.refl (.numeral 17)) e) (.refl ctx))) (.refl _))
  exact .conjIntro cell (memberBridge ((mapTwo .contextMember (.refl ctx)
    (roofKey (argument x)).symmEq).eqTrans (Proof.conjLeft (Proof.conjRight info))))

def pairSent (j f h x y a b : Term n) := pairTree f h (sent j x) (sent j y) a b

def certifyPair (j : Term n) (L : Proof Δ (Cert.valid s (scope log) f (sent j x) a))
    (R : Proof Δ (Cert.valid s (scope log) h (sent j y) b)) :
    Proof Δ (Cert.valid s (scope log) (joinF f h) (sent j (evidencePair x y))
      (pairSent j f h x y a b)) :=
  relabel (.refl _) (sendPair _ _ _).symmEq (combine L R)

def pathArg : Term n := tagTerm 0 .zero
def roofArg (m : Term n) := tagTerm 1 (push (plus m .one) .zero)
def roofBody (a b : Term n) := joinF (tagTerm 3 .zero) (joinF (Multi.path a) (Multi.path b))
def roofData (m : Term n) := evidencePair (roofArg m) (evidencePair pathArg pathArg)
def roofProof (a b m j : Term n) :=
  let f := Multi.path a
  let h := Multi.path b
  let v := sent j pathArg
  pairSent j (tagTerm 3 .zero) (joinF f h) (roofArg m) (evidencePair pathArg pathArg)
    (atomTree (tagTerm 3 .zero) (sent j (roofArg m)))
    (pairSent j f h pathArg pathArg (atomTree f v) (atomTree h v))

def certifyRoofBody (s log a b m j : Term n) :
    Proof Δ (Cert.valid s (scope log) (roofBody a b) (sent j (roofData m)) (roofProof a b m j)) :=
  certifyPair j (atomicInput _ _ _ (q := 3) (headEq _ _) (by decide) (by decide) (by decide) (by decide))
    (certifyPair j (atomicInput _ _ _ (q := 2) (headEq _ _) (by decide) (by decide) (by decide) (by decide))
      (atomicInput _ _ _ (q := 2) (headEq _ _) (by decide) (by decide) (by decide) (by decide)))

def roofTree (r a b m j : Term n) :=
  envelope (sourceF r) (sent j (Multi.commonArg m))
    (Retype.tree (roofProof a b m j) (tl (sourceF r)))

def certifyRoof (N p s m j : Term n)
    (hit : Proof Δ (pointsTo log (size log) (Multi.commonTarget a b) t r)) :
    Proof Δ (Cert.valid (world N p s) (scope log) (sourceF r) (sent j (Multi.commonArg m))
      (roofTree r a b m j)) := by
  have same := Proof.conjRight (Proof.conjRight hit)
  have tag := (Proof.conjLeft (weak same)).symmEq.eqTrans (headEq _ _)
  have child := Signature.unbind (Links.join same (formulaEq (receiverShape hit)))
  exact sealInstance tag (Multi.sendObj (plus m .one) (roofData m) (.unary .succ j))
    (Retype.retype (certifyRoofBody _ _ _ _ _ _) child)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
