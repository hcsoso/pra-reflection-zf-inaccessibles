import TimeTravelZF.TripAgreementTrackReturn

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

open Vault.Correspondence (agreement)

def caller (N p s log f x t r w m g y q : Term n) :=
  Formula.conj (holds N p s log f x t r w m)
    (.conj (compatible f g) (.conj (agreement w y f g) (ObjectWalk.Joint.valid f g s m q)))

def liveAtBirth (state : State Δ N p s book log vault shelf labels)
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (ok : Proof Δ (holds N p s log f x t r w (Env.obj w))) :
    Proof Δ (ObjectWalk.Joint.valid f f s (Env.obj w) (Env.obj w)) := by
  have D := read ok
  have e := mapOne .leftCode (mapOne bindings D.frame)
  have rows : Proof Δ (Rows.done s (Env.obj w) (Env.obj (Annotation.frame t)) (Env.obj w)) := by
    refine Inputs.build (mapOne Lists.size e) (.refl _) (.impIntro ?_)
    exact Rows.encode (Occurrence.transport
      (mapTwo getDefault (PRA.under _ e.symmEq) (.refl _)) (.refl _)
      (ObjectWalk.Mixed.reflexive (PRA.under _ D.rows) assumeEq))
  have src := ObjectWalk.Scoped.dispatch (Support.Check.Scope.shapeAt state.archive D.acc.index zero)
    (Proof.conjRight (Support.Check.Origin.fetch state.trace.rows D.acc.index zero)) rows
  have body := ObjectWalk.Scoped.equality D.source.symmEq src
  exact .conjIntro (ObjectWalk.Pass.bindings e.symmEq (.refl _) (.conjLeft body))
    (ObjectWalk.Pass.bindings (mapTwo (Lists.transform (.proj 1)) e.symmEq (.refl .one))
      (.refl _) (.conjRight body))

def start (state : State Δ N p s book log vault shelf labels)
    (zero : Proof Δ (.eq (Annotation.left t) .zero))
    (ok : Proof Δ (holds N p s log f x t r w (Env.obj w))) :
    Proof Δ (caller N p s log f x t r w (Env.obj w) f w (Env.obj w)) :=
  .conjIntro ok (.conjIntro (formulaEq (.refl _)) (.conjIntro (.refl _) (liveAtBirth state zero ok)))

def liftFormula (a : Term n) (live : Proof Δ (ObjectWalk.Joint.valid f g s m q)) :
    Proof Δ (ObjectWalk.Joint.valid f (.unary Commute.targetLift g) s m (push a q)) := by
  let ys : Fin 1 → Term n := Fin.cases g Fin.elim0
  have e := binaryComp (Δ := Δ) (Commute.targetRename liftIndex) (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))
  have eq := mapTwo .pairCode (Proof.refl (pair f f)) (mapTwo .pairCode e e)
  have body := ObjectWalk.Relabel.liftValid a .zero live
  exact .conjIntro ((mapTwo (paramCourse ObjectWalk.step) eq (.refl _)).eqTrans (.conjLeft body))
    ((mapTwo (paramCourse ObjectWalk.step) eq (.refl _)).eqTrans (.conjRight body))

def lift (a : Term n) (ok : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (caller N p s log f x t r w m (.unary Commute.targetLift g)
      (Env.extended false y a) (push a q)) := by
  have A := Proof.conjRight ok
  have B := Proof.conjRight A
  exact .conjIntro (.conjLeft ok) (.conjIntro (Links.join (.conjLeft A) (Vault.liftCompatible g))
    (.conjIntro ((Proof.conjLeft B).eqTrans (Vault.Dynamic.lifting y a g)) (liftFormula a (.conjRight B))))

def callerReturn (ok : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (ObjectWalk.Joint.valid f g (Mixed.boardFor s t) (Env.obj w) (shift q (width (Annotation.page t)))) :=
  ObjectWalk.Mixed.returnNote (read (Proof.conjLeft ok)).rows
    (.conjRight (.conjRight (.conjRight ok)))
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
