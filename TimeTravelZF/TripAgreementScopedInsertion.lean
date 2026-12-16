import TimeTravelZF.TripAgreementScopedRetag

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Scoped
open Rename.Embed (embedded)
variable {E : Formula n}
open Archive.Links.Cert.Vault.Special.Support.Check
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)
open Joint (valid)
open Rename.Embed (embedded)
open Archive.Links (pointsTo)
open Origin (insMatrix colMatrix)
variable {book log vault shelf labels : Term n}

def keepBound : Raise.Bound TriggerKeys.keepFirst 1 := by
  intro m Γ x b
  let ys : Fin 2 → Term m := Fin.cases x (Fin.cases b Fin.elim0)
  have h : Proof Γ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have q := ternaryComp .ifZero _ _ _ ys h h (unaryComp .succ _ ys h)
  exact replaceBound (Raise.addBump x 1).symmEq q.symmEq
    (Raise.choiceBound x (withinNext (withinSelf _)) (withinSelf _))

def insPresentation (sc : Proof Δ (Scope.shape w))
    (fit : Proof Δ (Scope.oneArg (rep w) (Scope.argsOf w) (Scope.bodyOf w))) :
    let mat := insMatrix (Scope.bodyOf w)
    Presentation Δ (.unary .succ (size (Env.obj w))) mat := by
  let c := Scope.bodyOf w
  let ys : Fin 1 → Term n := Fin.cases c Fin.elim0
  have e := binaryComp (Δ := Δ) (formulaRename TriggerKeys.keepFirst) (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))
  have len : Proof Δ (.eq (size (Env.obj w)) (.unary .succ (size (Scope.argsOf w)))) :=
    (mapOne Lists.size (PairRange.nonempty (Proof.conjLeft sc)).symmEq).eqTrans (sizeCons _ _)
  have eq := (Raise.addBump (Δ := Δ) (.unary .succ (size (Scope.argsOf w))) 1).eqTrans
    (mapOne .succ len.symmEq)
  exact ⟨.binary (formulaRename TriggerKeys.keepFirst) c .zero,
    liveEq (mapTwo scopedZF eq (.refl _)) (Raise.scope keepBound .zero (.conjRight fit)),
    unaryComp TriggerKeys.embedCode _ ys e⟩

def firstMember (sc : Proof Δ (Scope.shape w)) :
    Presentation Δ (.unary .succ (size (Env.obj w))) (joinCode 1 .zero .one) :=
  member (incBound (Grid.inside (Relabel.firstRep sc)))

variable (state : Origin.State Δ N p s book log vault shelf labels)
include state

def fullLeft (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 3))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m)) :
    let hole := Origin.leftHole (Scope.bodyOf (Annotation.frame t))
    Proof Δ (valid hole hole (boardFor s t) (Env.obj (Annotation.frame t)) (Reverse.rightEnv t m)) := by
  have sc := (state.left hit tag).reply.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have fit := Proof.impElim (Proof.conjLeft (.conjRight form)) (Proof.conjRight tag)
  have M := insPresentation sc fit
  have A := firstMember sc
  exact (A.join M.neg).bind.check (Rows.deliver _ _ _ (.conjLeft (.conjLeft ok)))

def fullRight (hit : Proof Δ (pointsTo log k f t r)) (tag : Proof Δ (tagged t 4))
    (ok : Proof Δ (Mixed.ready s t h (Env.obj (Annotation.frame t)) m)) :
    let hole := Origin.rightHole (Scope.bodyOf (Annotation.frame t))
    Proof Δ (valid hole hole (boardFor s t) (Env.obj (Annotation.frame t)) (Reverse.rightEnv t m)) := by
  have sc := (state.right hit tag).reply.frame
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight sc))
  have fit := Proof.impElim (Proof.conjLeft (.conjRight (.conjRight form))) (Proof.conjRight tag)
  have M := insPresentation sc fit
  have A := firstMember sc
  exact changeOrder ((A.join (M.join A.neg)).bind.check (Rows.deliver _ _ _ (.conjLeft (.conjLeft ok))))
end Scoped
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
