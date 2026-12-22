import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiation

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


open Inaccessible.Induction Aux Aux.Replay
open Indexed (W fetch)
open Substitution (lift)
open Target (raw l r)
open RenameCode (branch wrap)
variable {P : Program 3}

namespace Ternary
variable {p q : Program 2} {x y a b d m i j w z k u v : Term n} {f g : Program 3}
def scan (P : Program 3) := (paramCourse P).apply₂ (Indexed.address.apply₂ (.proj 0 : Program 3) (.proj 1)) (.proj 2)
def run (P : Program 3) (t x d : Term n) := Term.ternary (scan P) x d t
def key (x d : Term n) := WidthScan.key x d
def code (P : Program 3) (t x d : Term n) := Term.binary (paramCourse P) (key x d) t
def row (P : Program 3) (t x d : Term n) := Scan.slots (key x d) (.binary (paramTable P) (key x d) t)
def env (P : Program 3) (t x d : Term n) := Scan.inputs (key x d) (.binary (paramTable P) (key x d) t) t
def two (P : Program 3) (t : Term n) (p : Program 2) (x d a : Term n) := Formula.eq (.app p (row P t x d)) a
def three (P : Program 3) (t : Term n) (f : Program 3) (x d a : Term n) := Formula.eq (.app f (env P t x d)) a
def atCode (P : Program 3) (t x d : Term n) : Proof Δ (.eq (run P t x d) (code P t x d)) := by
  let σ := Scan.inputs x d t
  exact binaryComp (paramCourse P) _ _ σ
    ((binaryComp Indexed.address _ _ σ (.equation (.proj 0 σ))
      (.equation (.proj 1 σ))).eqTrans (Assembly.addressEq _ _)) (.equation (.proj 2 σ))
def expose (P : Program 3) (t x d : Term n) : Proof Δ (.eq (run P t x d) (.app P (env P t x d))) :=
  (atCode P t x d).eqTrans (courseEquation _ _ _)
def liftEq (h : Proof Δ (two P t p x d a)) : Proof Δ (three P t (lift p) x d a) :=
  (binaryComp p _ _ (env P t x d) (.equation (.proj 0 _)) (.equation (.proj 1 _))).eqTrans h
def src (P : Program 3) (t x d : Term n) : Proof Δ (two P t Indexed.X x d x) :=
  (unaryComp .leftCode _ (row P t x d) (.equation (.proj 0 _))).eqTrans
    (pairFields.left x (WidthScan.reserve x d))
def depth (P : Program 3) (t x d : Term n) : Proof Δ (two P t W x d d) := by
  let σ := row P t x d
  have i : Proof Δ (.eq (.app (.proj 0) σ) (key x d)) := .equation (.proj 0 σ)
  exact (binaryComp .sub _ _ σ (binaryComp .sub _ _ σ
    (unaryComp .rightCode _ σ i) (unaryComp .leftCode _ σ i))
    (unaryComp .leftCode _ σ i)).eqTrans (WidthScan.extract _ _)
def prior (h : Proof Δ (two P t p x d a)) (e : Proof Δ (two P t q x d b))
    (lt : Proof Δ (Internal.lower (key x d) (.unary .succ (key a b)))) :
    Proof Δ (three P t (lift (fetch p q)) x d (run P t a b)) := by
  let σ := row P t x d
  have ad := binaryComp .pairCode _ _ σ h (binaryComp .add _ _ σ h (binaryComp .add _ _ σ h e))
  exact liftEq ((ternaryComp .readTable _ _ _ σ (.equation (.proj 0 _)) (.equation (.proj 1 _)) ad).eqTrans
    ((TreeScan.paramRead P t lt).eqTrans (atCode P t a b).symmEq))
def hit (j : Nat) (tag : Proof Δ (two P t (Scan.MP.lhs Indexed.X) x d (.numeral j)))
    (g : Program 3) (h : Proof Δ (three P t f x d a)) :
    Proof Δ (three P t (RenameCode.branch j f g) x d a) := by
  have u : Proof Δ (two P t (Symbol.flag (Scan.MP.lhs Indexed.X) (constNat 2 j)) x d  .one) :=
    gateIntro tag (constantAt j (row P t x d)) (.refl _) (constantAt 1 (row P t x d))
  exact takeSucc _ g f (env P t x d) (liftEq u) h


def skip (j : Nat) (e : Proof Δ (Formula.eq (hd x) (.numeral j)).neg)
    (g : Program 3) (h : Proof Δ (three P t f x d a)) :
    Proof Δ (three P t (RenameCode.branch j g f) x d a) := by
  exact takeZero _ f g (env P t x d) (liftEq (Elevate.miss
    ((unaryComp tailP Indexed.X (row P t x d) (src P t x d)).eqTrans
      (unaryComp .leftCode .pred (Fin.cases x Fin.elim0) (.refl _))) (constantAt j (row P t x d)) e)) h

def pass {i j : Nat} (lt : i < j) (g : Program 3)
    (h : Proof Δ (three P t f (tagTerm j x) d a)) :
    Proof Δ (three P t (RenameCode.branch i g f) (tagTerm j x) d a) :=
  skip i (.impIntro (.impElim (Anchor.distinct j i (by omega))
    ((headEq _ _).symmEq.eqTrans assumeEq))) g h

def takeTag (j : Nat) (g : Program 3) (h : Proof Δ (three P t f (tagTerm j x) d a)) :
    Proof Δ (three P t (RenameCode.branch j f g) (tagTerm j x) d a) :=
  hit j (Scan.MP.left (src P t (tagTerm j x) d)) g h

def tagged (j : Nat) (h : Proof Δ (three P t f x d a)) :
    Proof Δ (three P t (wrap j f) x d (tagTerm j a)) :=
  binaryComp .nodeCode _ _ _ (constantAt _ _) h

def body (P : Program 3) (t d : Term n) (j : Nat) (x : Term n) :
    Proof Δ (two P t Target.raw (tagTerm j x) d x) :=
  Scan.MP.right (src P t (tagTerm j x) d)

def left (P : Program 3) (t d : Term n) (j : Nat) (x y : Term n) :
    Proof Δ (two P t Target.l (joinCode j x y) d x) :=
  (unaryComp .leftCode _ _ (body P t d j (pair x y))).eqTrans (pairFields.left _ _)

def right (P : Program 3) (t d : Term n) (j : Nat) (x y : Term n) :
    Proof Δ (two P t Target.r (joinCode j x y) d y) :=
  (unaryComp .rightCode _ _ (body P t d j (pair x y))).eqTrans (pairFields.right _ _)

end Ternary


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
