import TimeTravelZF.TripAgreementScopedDispatch

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

/-- The frame and the source are fixed. The physical payload, the
annotation and the image list move together. -/
def holds (N p s log f x t r w m : Term n) :=
  Formula.conj (Mixed.ticket N p s f x t)
    (.conj (pointsTo log (size log) f t r)
    (.conj (.eq (sourceF r) f)
    (.conj (.eq (Annotation.frame t) w)
      (ObjectWalk.Mixed.ready s t (Env.obj w) (Env.obj w) m))))

structure Data (Δ : List (Formula n)) (N p s log f x t r w m : Term n) where
  acc : Mixed.Access Δ N p s log f x t r
  source : Proof Δ (.eq (sourceF r) f)
  frame : Proof Δ (.eq (Annotation.frame t) w)
  rows : Proof Δ (ObjectWalk.Mixed.ready s t (Env.obj w) (Env.obj w) m)

def read (ok : Proof Δ (holds N p s log f x t r w m)) : Data Δ N p s log f x t r w m := by
  have A := Proof.conjRight (Proof.conjRight ok)
  have B := Proof.conjRight A
  exact ⟨⟨.conjLeft ok,.conjLeft (.conjRight ok)⟩,.conjLeft A,
    .conjLeft B,.conjRight B⟩

def pack (D : Data Δ N p s log f x t r w m) : Proof Δ (holds N p s log f x t r w m) :=
  .conjIntro D.acc.value (.conjIntro D.acc.index (.conjIntro D.source
    (.conjIntro D.frame D.rows)))

def noteZero (a b c w : Term n) : Proof Δ (.eq (Annotation.left (Mixed.note a b c w)) .zero) := by
  let q := originAt a b c
  exact .conjLeft (header (count q) (.unary .succ (count q)) (count q)
    (fresh a q) (mark a q) (snd (roof a q)) (fresh a q) .zero .zero w .zero)

def initial (a b c l : Term n)
    (acc : Mixed.Access Δ N p s log f x (Mixed.note a b c w) (Mixed.pointer l f))
    (rows : Proof Δ (ObjectWalk.Mixed.initialized s (Mixed.note a b c w) w)) :
    Proof Δ (holds N p s log f x (Mixed.note a b c w) (Mixed.pointer l f) w (Env.obj w)) := by
  let q := originAt a b c
  have e := header (Δ := Δ) (count q) (.unary .succ (count q)) (count q)
    (fresh a q) (mark a q) (snd (roof a q)) (fresh a q) .zero .zero w .zero
  have eq := (mapOne .leftCode (pairFields.right (Γ := Δ) (size l)
    (pair f (pair .zero (pair .zero .zero))))).eqTrans (pairFields.left _ _)
  exact pack ⟨acc,eq,.conjRight e,rows⟩

def draw (y k : Term n) (ok : Proof Δ (holds N p s log f x t r w m)) :
    Proof Δ (holds N p (output N s y (.unary .succ k)) log f x t r w m) := by
  have D := read ok
  exact pack ⟨⟨Mixed.laterTicket y k D.acc.value,D.acc.index⟩,D.source,D.frame,
    ObjectWalk.Mixed.later _ _ _ D.rows⟩

def append (b : Term n) (ok : Proof Δ (holds N p s log f x t r w m)) :
    Proof Δ (holds N p s (snoc log b) f x t r w m) := by
  have D := read ok
  exact pack ⟨⟨D.acc.value,Mixed.laterHit b D.acc.index⟩,D.source,D.frame,D.rows⟩

def move (ok : Proof Δ (holds N p s log h x t r w m))
    (call : Proof Δ (Mixed.useAt N p s y z j a d u v key f l))
    (sub : Proof Δ (Internal.lower (Denials.rank f) (required h))) :
    Proof Δ (holds N p (result s a d u v j z) log h (sent j x) (moved a u t) r w (shift m (width u))) := by
  have D := read ok
  have e := header (Δ := Δ) (plus (width u) (Annotation.keyDot t)) (plus (width u) (Annotation.markDot t))
    (Annotation.origin t) (copy (Annotation.keyData t) (width u) (cap a))
    (copy (Annotation.markData t) (width u) (cap a)) (Annotation.page t) (Annotation.pivot t)
    (Annotation.counter t) (Annotation.left t) (Annotation.frame t) (Annotation.deps t)
  exact pack ⟨D.acc.move call sub,D.source,
    (Proof.conjRight e).eqTrans D.frame,ObjectWalk.Mixed.copied _ _ _ _ _ _ D.rows⟩
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
