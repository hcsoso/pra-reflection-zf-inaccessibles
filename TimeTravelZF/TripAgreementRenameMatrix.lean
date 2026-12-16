import TimeTravelZF.TriggerEmbedDescent

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Relabel
open Rename (act)
variable {op : Program 2}
open TriggerKeys (keepFirst swapFirst)
open Joint (valid mask maskPush)

open Rename.Embed (embedded)
open Archive.Links.Cert.Vault.Special.Support.Check.Origin (insMatrix colMatrix)

def matrixEq (op : Program 2) (sc : Proof Δ (fitsAt d c)) :
    Proof Δ (.eq (.unary (TriggerKeys.matrix op) c)
      (.binary (Commute.targetRename op) (embedded c) .zero)) := by
  let ys : Fin 1 → Term n := Fin.cases c Fin.elim0
  have e := binaryComp (Δ := Δ) (formulaRename op) (.proj 0) (.zero 1) ys
    (.equation (.proj 0 ys)) (.equation (.zero ys))
  exact (unaryComp TriggerKeys.embedCode _ ys e).eqTrans (Commute.Embed.renameFormula op .zero sc)

def onMatrix (read : Reads op (rise y) (rise w)) (sc : Proof Δ (fitsAt d c))
    (old : Proof Δ (ObjectWalk.compare f (embedded c) s x y)) :
    Proof Δ (ObjectWalk.compare f (.unary (TriggerKeys.matrix op) c) s x w) := by
  have e := matrixEq op sc
  exact (mapTwo (paramCourse ObjectWalk.step)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode e e)) (.refl _)).eqTrans (mappedRight read old)

def insertCompare (b : Term n) (sc : Proof Δ (fitsAt d c))
    (old : Proof Δ (ObjectWalk.compare f (embedded c) s x (push a y))) :
    Proof Δ (ObjectWalk.compare f (insMatrix c) s x (push a (push b y))) := by
  refine onMatrix (op := keepFirst) ?_ sc old
  intro Γ i
  simpa only [push,rise,Term.rename_binary] using keepReads (rise a) (rise b) (rise y) (Γ := Γ) i

def collectCompare (h : Term n) (sc : Proof Δ (fitsAt d c))
    (old : Proof Δ (ObjectWalk.compare f (embedded c) s x (push a (push b y)))) :
    Proof Δ (ObjectWalk.compare f (colMatrix c) s x (push b (push a (push h y)))) := by
  refine onMatrix (op := swapFirst) ?_ sc old
  intro Γ i
  simpa only [push,rise,Term.rename_binary] using swapReads (rise a) (rise b) (rise h) (rise y) (Γ := Γ) i

def maskTwo (a b y : Term n) :
    Proof Δ (.eq (mask (push a (push b y))) (push .one (push .one (mask y)))) :=
  (maskPush _ _).eqTrans (mapTwo .nodeCode (.refl _) (maskPush _ _))

def insertMatrix (b : Term n) (sc : Proof Δ (fitsAt d c))
    (old : Proof Δ (valid f (embedded c) s x (push a y))) :
    Proof Δ (valid f (insMatrix c) s x (push a (push b y))) :=
  .conjIntro (insertCompare b sc (.conjLeft old))
    (Pass.bindings (.refl _) (maskTwo _ _ _) (insertCompare .one sc
      (Pass.bindings (.refl _) (maskPush _ _).symmEq (.conjRight old))))

def collectMatrix (h : Term n) (sc : Proof Δ (fitsAt d c))
    (old : Proof Δ (valid f (embedded c) s x (push a (push b y)))) :
    Proof Δ (valid f (colMatrix c) s x (push b (push a (push h y)))) := by
  have e := (maskPush (Δ := Δ) b (push a (push h y))).eqTrans
    (mapTwo .nodeCode (.refl _) (maskTwo _ _ _))
  exact .conjIntro (collectCompare h sc (.conjLeft old))
    (Pass.bindings (.refl _) e (collectCompare .one sc
      (Pass.bindings (.refl _) (maskTwo _ _ _).symmEq (.conjRight old))))
end Relabel
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
